//! `warpspec upgrade`: replaces this warpspec, and the tla-gpu-gen beside it, with a GitHub
//! release's binaries
//!
//! The archive is the one `.github/workflows/release.yml` uploads for this binary's target, and
//! nothing is extracted or replaced until its SHA-256 matches the release's `SHA256SUMS.txt`
//! (or, for a release from before that file, the archive's own `.sha256`). Each binary is
//! written beside the one it replaces and renamed over it, so a failed upgrade leaves the old
//! command working. An install a package manager owns (Homebrew, cargo, npm) is left to it
//!
//! `WARPSPEC_UPGRADE_API` and `WARPSPEC_UPGRADE_DOWNLOAD` point the release lookup and the
//! downloads at a mirror; with either set, plain HTTP is allowed, which the tests use to serve
//! a release from a local server

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use clap::Args;

use crate::download;

/// The repository whose releases hold the binaries
const REPO: &str = "praveenperera/warpspec";

/// Overrides the GitHub API base for the repository, `{base}/releases/latest`
const API_ENV: &str = "WARPSPEC_UPGRADE_API";

/// Overrides the download base, `{base}/{tag}/{asset}`
const DOWNLOAD_ENV: &str = "WARPSPEC_UPGRADE_DOWNLOAD";

/// The release's combined checksum file, one `sha256sum` line per archive
const SUMS: &str = "SHA256SUMS.txt";

const BIN: &str = "warpspec";
const GEN: &str = "tla-gpu-gen";

#[derive(Args)]
pub struct UpgradeArgs {
    /// Only report whether a newer release exists; nothing is downloaded or replaced
    #[arg(long)]
    check: bool,
    /// Install this release tag, such as v0.3.0, instead of the latest; an older one is
    /// installed too
    #[arg(long = "version", value_name = "TAG")]
    tag: Option<String>,
    /// Remove a tla-gpu-gen left beside warpspec by an older release once the new release no
    /// longer ships one; without it a terminal asks, and anything else keeps it
    #[arg(long)]
    remove_legacy_gen: bool,
    /// Do not ask before replacing the binaries. Never removes tla-gpu-gen by itself
    #[arg(long, short = 'y')]
    yes: bool,
    /// Replace a binary under cargo's bin directory anyway, which leaves cargo's own record of
    /// the install stale. Homebrew and npm installs are never replaced
    #[arg(long)]
    force: bool,
    /// Print whether this warpspec runs a tla-gpu-gen beside it or has the generator built in,
    /// which an older warpspec reads before it lets an upgrade drop tla-gpu-gen
    #[arg(long, hide = true)]
    print_generator: bool,
}

/// Where a warpspec finds its generator
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GeneratorKind {
    /// It runs the tla-gpu-gen beside it, which its release ships
    Companion,
    /// The generator is built in, so tla-gpu-gen is no longer needed
    Builtin,
}

impl GeneratorKind {
    /// The line `upgrade --print-generator` prints, which a release without the flag never does
    fn marker(self) -> &'static str {
        match self {
            Self::Companion => "generator: companion",
            Self::Builtin => "generator: builtin",
        }
    }
}

/// This build's generator: it runs tla-gpu-gen, so an upgrade to a release that drops the
/// generator is allowed only once that release's warpspec says it has one built in
const THIS_GENERATOR: GeneratorKind = GeneratorKind::Companion;

/// The name of the lock file in the install directory that serializes upgrades
const LOCK_FILE: &str = ".warpspec-upgrade.lock";

/// A release target this binary can be replaced from, as release.yml names its archives
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target {
    LinuxX64,
    LinuxArm64,
    MacArm64,
    MacX64,
    WindowsX64,
}

impl Target {
    /// The target this binary was built for, when a release ships one
    fn current() -> Option<Self> {
        if cfg!(all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        )) {
            Some(Self::LinuxX64)
        } else if cfg!(all(
            target_os = "linux",
            target_arch = "aarch64",
            target_env = "gnu"
        )) {
            Some(Self::LinuxArm64)
        } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            Some(Self::MacArm64)
        } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
            Some(Self::MacX64)
        } else if cfg!(all(
            target_os = "windows",
            target_arch = "x86_64",
            target_env = "msvc"
        )) {
            Some(Self::WindowsX64)
        } else {
            None
        }
    }

    fn triple(self) -> &'static str {
        match self {
            Self::LinuxX64 => "x86_64-unknown-linux-gnu",
            Self::LinuxArm64 => "aarch64-unknown-linux-gnu",
            Self::MacArm64 => "aarch64-apple-darwin",
            Self::MacX64 => "x86_64-apple-darwin",
            Self::WindowsX64 => "x86_64-pc-windows-msvc",
        }
    }

    /// Windows ships a .zip, the rest a .tar.gz
    fn archive_ext(self) -> &'static str {
        match self {
            Self::WindowsX64 => "zip",
            _ => "tar.gz",
        }
    }

    fn exe_suffix(self) -> &'static str {
        match self {
            Self::WindowsX64 => ".exe",
            _ => "",
        }
    }
}

/// One dot-separated part of a prerelease, ordered as semver orders them: numbers below names
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum PreIdent {
    Num(u64),
    Name(String),
}

/// A release version, `MAJOR.MINOR.PATCH` with an optional `-PRERELEASE`
#[derive(Clone, Debug, PartialEq, Eq)]
struct Version {
    core: (u64, u64, u64),
    pre: Vec<PreIdent>,
    text: String,
}

impl Version {
    /// Parses `v?MAJOR.MINOR.PATCH(-PRERELEASE)?` strictly: numbers without leading zeros and
    /// prerelease identifiers of `[0-9A-Za-z-]`. Build metadata is refused, as dropping it
    /// would fetch another release than the tag named
    fn parse(text: &str) -> Result<Self, String> {
        let bad = || format!("{text:?} is not a version such as 0.3.0, v0.3.0 or v0.3.0-rc.1");
        let bare = text.strip_prefix('v').unwrap_or(text);
        let (core, pre) = bare
            .split_once('-')
            .map_or((bare, None), |(c, p)| (c, Some(p)));
        let number = |n: &str| {
            let digits = !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit());
            let leading_zero = n.len() > 1 && n.starts_with('0');
            (digits && !leading_zero)
                .then(|| n.parse::<u64>().ok())
                .flatten()
        };
        let nums: Vec<u64> = core
            .split('.')
            .map(|n| number(n).ok_or_else(bad))
            .collect::<Result<_, _>>()?;
        let [major, minor, patch] = nums[..] else {
            return Err(bad());
        };
        let pre = match pre {
            None => Vec::new(),
            Some(p) => p
                .split('.')
                .map(|id| {
                    let allowed = |b: u8| b.is_ascii_alphanumeric() || b == b'-';
                    if id.is_empty() || !id.bytes().all(allowed) {
                        Err(bad())
                    } else if id.bytes().all(|b| b.is_ascii_digit()) {
                        number(id).map(PreIdent::Num).ok_or_else(bad)
                    } else {
                        Ok(PreIdent::Name(id.to_owned()))
                    }
                })
                .collect::<Result<_, _>>()?,
        };
        Ok(Self {
            core: (major, minor, patch),
            pre,
            text: bare.to_owned(),
        })
    }

    /// The release tag naming this version
    fn tag(&self) -> String {
        format!("v{}", self.text)
    }
}

impl Ord for Version {
    fn cmp(&self, other: &Self) -> Ordering {
        self.core.cmp(&other.core).then_with(|| {
            // a prerelease comes before its release
            match (self.pre.is_empty(), other.pre.is_empty()) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Greater,
                (false, true) => Ordering::Less,
                (false, false) => self.pre.cmp(&other.pre),
            }
        })
    }
}

impl PartialOrd for Version {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

/// A SHA-256 digest, parsed from 64 hex digits
#[derive(Clone, Copy, PartialEq, Eq)]
struct Digest([u8; 32]);

impl Digest {
    fn parse_hex(hex: &str) -> Option<Self> {
        if hex.len() != 64 || !hex.is_ascii() {
            return None;
        }
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()?;
        }
        Some(Self(out))
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|b| write!(f, "{b:02x}"))
    }
}

/// A checksum file's digests by file name
struct Checksums(BTreeMap<String, Digest>);

impl Checksums {
    /// `sha256sum` output: `<hex>  <name>`, or `<hex> *<name>` in binary mode; lines that are
    /// neither are skipped, and a name listed twice with different digests is refused
    fn parse(text: &str) -> Result<Self, String> {
        let mut sums = BTreeMap::new();
        for line in text.lines() {
            let Some((hex, name)) = line.trim_end().split_once(char::is_whitespace) else {
                continue;
            };
            let name = name.trim_start();
            let name = name.strip_prefix('*').unwrap_or(name);
            let Some(digest) = Digest::parse_hex(hex) else {
                continue;
            };
            if sums
                .insert(name.to_owned(), digest)
                .is_some_and(|d| d != digest)
            {
                return Err(format!("the checksums list {name} twice, differently"));
            }
        }
        Ok(Self(sums))
    }

    fn get(&self, name: &str) -> Option<Digest> {
        self.0.get(name).copied()
    }
}

/// Who owns the installed binary, and so who replaces it
#[derive(Clone, Debug, PartialEq, Eq)]
enum Owner {
    /// install.sh, install.ps1, a release archive or a hand copy: this command replaces it
    Standalone,
    Homebrew,
    /// `cargo install` into `root`, whose bin/ holds the binary
    Cargo {
        root: PathBuf,
    },
    Npm(NpmScope),
}

/// Which npm install a binary under node_modules belongs to
#[derive(Clone, Debug, PartialEq, Eq)]
enum NpmScope {
    /// `npm install -g`, under the global prefix
    Global,
    /// A project's own dependency, in `project`/node_modules
    Local { project: PathBuf },
    /// npx's cache, which `npx warpspec@latest` refreshes
    Npx,
}

impl Owner {
    /// The command that upgrades this install where it is, or none for a standalone one
    fn upgrade_command(&self) -> Option<String> {
        match self {
            Self::Standalone => None,
            Self::Homebrew => Some("brew upgrade warpspec".to_owned()),
            // --root names this install, as CARGO_INSTALL_ROOT or install.root could send a
            // bare `cargo install` elsewhere
            Self::Cargo { root } => Some(format!(
                "cargo install --locked --force --root {} --git https://github.com/praveenperera/warpspec warpspec tla-gpu-gen",
                shell_quote(root)
            )),
            Self::Npm(NpmScope::Global) => Some("npm install -g warpspec@latest".to_owned()),
            Self::Npm(NpmScope::Local { project }) => Some(format!(
                "cd {} && npm install warpspec@latest",
                shell_quote(project)
            )),
            Self::Npm(NpmScope::Npx) => Some("npx warpspec@latest".to_owned()),
        }
    }

    fn name(&self) -> &'static str {
        match self {
            Self::Standalone => "a standalone install",
            Self::Homebrew => "Homebrew",
            Self::Cargo { .. } => "cargo",
            Self::Npm(_) => "npm",
        }
    }
}

/// `path` as a shell argument: bare when it holds only characters no shell treats specially,
/// else quoted (single quotes on Unix, double quotes on Windows, whose paths cannot hold `"`)
fn shell_quote(path: &Path) -> String {
    let text = path.to_string_lossy();
    // canonical Windows paths carry the verbatim prefix, which cmd and PowerShell need not see
    let text = text.strip_prefix(r"\\?\").unwrap_or(&text);
    let safe = !text.is_empty()
        && text.chars().all(|c| {
            c.is_ascii_alphanumeric() || "/._-+:,@%".contains(c) || (cfg!(windows) && c == '\\')
        });
    if safe {
        text.to_owned()
    } else if cfg!(windows) {
        format!("\"{text}\"")
    } else {
        format!("'{}'", text.replace('\'', r"'\''"))
    }
}

/// The installed warpspec: its real path, symlinks resolved, and who owns it
struct Install {
    exe: PathBuf,
    dir: PathBuf,
    owner: Owner,
}

impl Install {
    fn locate() -> Result<Self, String> {
        let exe = std::env::current_exe().map_err(|e| format!("find this executable: {e}"))?;
        // Homebrew links bin/warpspec into its Cellar; replacing the link would break brew's
        // own bookkeeping, so the owner is judged by where the file really is
        let exe =
            std::fs::canonicalize(&exe).map_err(|e| format!("resolve {}: {e}", exe.display()))?;
        let dir = exe
            .parent()
            .ok_or_else(|| format!("{} has no directory", exe.display()))?
            .to_path_buf();
        let owner = owner_of(&dir, &cargo_bins());
        Ok(Self { exe, dir, owner })
    }
}

/// cargo's configured bin directories: `$CARGO_HOME/bin` (else `~/.cargo/bin`) and
/// `$CARGO_INSTALL_ROOT/bin`, canonical
fn cargo_bins() -> Vec<PathBuf> {
    let var = |name| {
        std::env::var_os(name)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    let home = var("CARGO_HOME").or_else(|| home_dir().map(|h| h.join(".cargo")));
    [home, var("CARGO_INSTALL_ROOT")]
        .into_iter()
        .flatten()
        .filter_map(|root| std::fs::canonicalize(root.join("bin")).ok())
        .collect()
}

/// Whether `dir` is the `bin` of a cargo install root whose records list warpspec, as
/// `cargo install --root` writes them
fn cargo_records_list_warpspec(dir: &Path) -> bool {
    if dir.file_name().is_none_or(|n| n != "bin") {
        return false;
    }
    let Some(root) = dir.parent() else {
        return false;
    };
    [".crates.toml", ".crates2.json"].iter().any(|record| {
        std::fs::read_to_string(root.join(record))
            .is_ok_and(|text| text.contains("\"warpspec\"") || text.contains("\"warpspec.exe\""))
    })
}

fn home_dir() -> Option<PathBuf> {
    let var = if cfg!(windows) { "USERPROFILE" } else { "HOME" };
    std::env::var_os(var)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

/// Who owns a binary in `dir` (canonical), given cargo's canonical bin directories
fn owner_of(dir: &Path, cargo_bins: &[PathBuf]) -> Owner {
    let names: Vec<_> = dir.components().map(|c| c.as_os_str()).collect();
    if names.iter().any(|n| *n == "Cellar") {
        Owner::Homebrew
    } else if let Some(at) = names.iter().position(|n| *n == "node_modules") {
        let project: PathBuf = dir.components().take(at).collect();
        let scope = if names.iter().any(|n| *n == "_npx") {
            NpmScope::Npx
        } else if project.join("package.json").is_file() {
            NpmScope::Local { project }
        } else {
            NpmScope::Global
        };
        Owner::Npm(scope)
    } else if cargo_bins.iter().any(|b| b == dir) || cargo_records_list_warpspec(dir) {
        Owner::Cargo {
            root: dir.parent().unwrap_or(dir).to_path_buf(),
        }
    } else {
        Owner::Standalone
    }
}

/// Where a release's metadata and assets come from
struct Source {
    api: String,
    download: String,
    /// Whether plain HTTP may be used, only for a base set by environment
    allow_http: bool,
}

impl Source {
    fn from_env() -> Self {
        let var = |name| std::env::var(name).ok().filter(|v| !v.is_empty());
        let api = var(API_ENV);
        let download = var(DOWNLOAD_ENV);
        let allow_http = api.is_some() || download.is_some();
        Self {
            api: api.unwrap_or_else(|| format!("https://api.github.com/repos/{REPO}")),
            download: download
                .unwrap_or_else(|| format!("https://github.com/{REPO}/releases/download")),
            allow_http,
        }
    }

    fn fetch(&self, url: &str, dest: &Path) -> Result<(), String> {
        let protocols = if self.allow_http {
            "=http,https"
        } else {
            "=https"
        };
        let out = crate::proc::output(
            Command::new("curl")
                .args(["--proto", protocols, "-fsSL", "--retry", "2", "-o"])
                .arg(dest)
                .arg(url),
        )
        .map_err(|e| format!("run curl: {e}"))?;
        if out.status.success() {
            Ok(())
        } else {
            Err(format!(
                "download {url}: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ))
        }
    }

    /// The latest published release's version, as GitHub's API names it (never a prerelease)
    fn latest(&self, scratch: &Path) -> Result<Version, String> {
        #[derive(serde::Deserialize)]
        struct Release {
            tag_name: String,
        }
        let url = format!("{}/releases/latest", self.api);
        let dest = scratch.join("latest.json");
        self.fetch(&url, &dest)?;
        let text =
            std::fs::read_to_string(&dest).map_err(|e| format!("read {}: {e}", dest.display()))?;
        let release: Release = serde_json::from_str(&text)
            .map_err(|e| format!("{url} is not a GitHub release: {e}"))?;
        Version::parse(&release.tag_name)
    }

    /// Fails unless GitHub has a published release with exactly this tag
    fn require_release(&self, version: &Version, scratch: &Path) -> Result<(), String> {
        #[derive(serde::Deserialize)]
        struct Release {
            tag_name: String,
        }
        let url = format!("{}/releases/tags/{}", self.api, version.tag());
        let dest = scratch.join("release.json");
        self.fetch(&url, &dest)
            .map_err(|e| format!("no release {}: {e}", version.tag()))?;
        let text =
            std::fs::read_to_string(&dest).map_err(|e| format!("read {}: {e}", dest.display()))?;
        let release: Release = serde_json::from_str(&text)
            .map_err(|e| format!("{url} is not a GitHub release: {e}"))?;
        if release.tag_name == version.tag() {
            Ok(())
        } else {
            Err(format!(
                "{url} names release {}, not {}",
                release.tag_name,
                version.tag()
            ))
        }
    }

    fn asset_url(&self, version: &Version, asset: &str) -> String {
        format!("{}/{}/{asset}", self.download, version.tag())
    }

    /// The archive's digest from `SHA256SUMS.txt`, else from the archive's own `.sha256`,
    /// which releases before the combined file shipped
    fn expected_digest(
        &self,
        version: &Version,
        base: &str,
        archive: &str,
        scratch: &Path,
    ) -> Result<Digest, String> {
        let mut tried = Vec::new();
        for asset in [SUMS.to_owned(), format!("{base}.sha256")] {
            let dest = scratch.join(&asset);
            match self.fetch(&self.asset_url(version, &asset), &dest) {
                Ok(()) => {
                    let text =
                        std::fs::read_to_string(&dest).map_err(|e| format!("read {asset}: {e}"))?;
                    return Checksums::parse(&text)?
                        .get(archive)
                        .ok_or_else(|| format!("{asset} of {} lists no {archive}", version.tag()));
                }
                Err(e) => tried.push(e),
            }
        }
        Err(format!(
            "no checksums for {}: {}",
            version.tag(),
            tried.join("; ")
        ))
    }
}

/// Whether the installed version needs replacing
#[derive(Debug, PartialEq, Eq)]
enum Status {
    UpToDate,
    Available,
    /// The installed version is newer than the latest release, as a build from master is
    Ahead,
}

fn status(installed: &Version, release: &Version) -> Status {
    match installed.cmp(release) {
        Ordering::Less => Status::Available,
        Ordering::Equal => Status::UpToDate,
        Ordering::Greater => Status::Ahead,
    }
}

/// What to do with a tla-gpu-gen beside warpspec once the new release no longer ships one
#[derive(Debug, PartialEq, Eq)]
enum LegacyGen {
    Remove,
    Ask,
    Keep,
}

/// Removal only on the flag or an answer at a terminal; `--yes` never removes it
fn legacy_gen_choice(remove_flag: bool, interactive: bool) -> LegacyGen {
    if remove_flag {
        LegacyGen::Remove
    } else if interactive {
        LegacyGen::Ask
    } else {
        LegacyGen::Keep
    }
}

pub fn run(args: &UpgradeArgs) -> ExitCode {
    match upgrade(args, &mut download::Terminal) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("warpspec: {e}");
            ExitCode::from(1)
        }
    }
}

fn upgrade(args: &UpgradeArgs, prompt: &mut impl download::Prompt) -> Result<(), String> {
    if args.print_generator {
        println!("{}", THIS_GENERATOR.marker());
        return Ok(());
    }
    let installed = Version::parse(env!("CARGO_PKG_VERSION")).expect("the crate version parses");
    let install = Install::locate()?;
    let managed = install.owner.upgrade_command();
    let blocked = match install.owner {
        Owner::Standalone => false,
        Owner::Cargo { .. } => !args.force,
        Owner::Homebrew | Owner::Npm(_) => true,
    };
    if blocked && !args.check {
        let mut msg = format!(
            "{} is managed by {}; upgrade it with: {}",
            install.exe.display(),
            install.owner.name(),
            managed.as_deref().expect("a managed install has a command")
        );
        if matches!(install.owner, Owner::Cargo { .. }) {
            msg.push_str(" (or pass --force to replace it anyway)");
        }
        return Err(msg);
    }
    let target = Target::current().ok_or_else(|| {
        "no release binary is built for this platform; build with: cargo install --locked --git https://github.com/praveenperera/warpspec warpspec tla-gpu-gen".to_owned()
    })?;

    let source = Source::from_env();
    let scratch = scratch_dir()?;
    let wanted = match &args.tag {
        Some(tag) => Version::parse(tag)?,
        None => source.latest(scratch.path())?,
    };
    let state = status(&installed, &wanted);

    if args.check {
        if args.tag.is_some() {
            source.require_release(&wanted, scratch.path())?;
        }
        match state {
            Status::UpToDate => println!("warpspec {installed} is up to date"),
            Status::Ahead => {
                println!(
                    "warpspec {installed} is newer than release {}",
                    wanted.tag()
                )
            }
            Status::Available => {
                println!(
                    "warpspec {} is available (installed: {installed})",
                    wanted.tag()
                );
                match managed {
                    Some(cmd) => println!("upgrade with: {cmd}"),
                    None => println!("upgrade with: warpspec upgrade"),
                }
            }
        }
        return Ok(());
    }
    let gen_dest = install.dir.join(format!("{GEN}{}", target.exe_suffix()));
    // only the latest release is skipped when not newer; a named tag is installed as asked
    if args.tag.is_none() && state != Status::Available {
        println!(
            "warpspec {installed} is up to date (latest release {})",
            wanted.tag()
        );
        if args.remove_legacy_gen && gen_dest.is_file() {
            let lock = InstallLock::acquire(&install.dir)?;
            remove_companion(&lock, &install.exe, &gen_dest)?;
        }
        return Ok(());
    }

    if !args.yes
        && download::interactive()
        && !prompt.confirm(&format!(
            "Replace warpspec {installed} in {} with {}?",
            install.dir.display(),
            wanted.tag()
        ))
    {
        return Err("upgrade cancelled".to_owned());
    }

    let release = fetch_release(&source, &wanted, target, &scratch)?;
    // one upgrade at a time per install, so two never interleave their renames
    let lock = InstallLock::acquire(&install.dir)?;
    // both new binaries are written beside the old ones before either is replaced, and a
    // failure replacing warpspec puts the old generator back, so the pair never mixes releases
    let staged_gen = match &release.generator {
        NewGenerator::Companion(new_gen) => Some(Staged::write(new_gen, &gen_dest)?),
        NewGenerator::Builtin => None,
    };
    let staged_bin = Staged::write(&release.bin, &install.exe)?;
    install_pair(staged_gen, staged_bin)?;
    eprintln!(
        "warpspec: upgraded {installed} to {} in {}",
        wanted.tag(),
        install.dir.display()
    );

    let builtin = release.generator == NewGenerator::Builtin;
    if builtin && gen_dest.is_file() {
        handle_legacy_gen(
            &lock,
            &install.exe,
            &gen_dest,
            args.remove_legacy_gen,
            prompt,
        )?;
    } else if args.remove_legacy_gen && !builtin {
        eprintln!(
            "warpspec: kept {}: {} still ships it and warpspec runs it",
            gen_dest.display(),
            wanted.tag()
        );
    }
    Ok(())
}

/// Removes tla-gpu-gen only when the warpspec installed at `exe` now reports a built-in
/// generator: that file, not a release of the same version, is what runs next, and a source
/// build of that version may still need its companion
fn remove_companion(_lock: &InstallLock, exe: &Path, gen_path: &Path) -> Result<(), String> {
    if !reports_builtin_generator(exe) {
        return Err(format!(
            "kept {}: the installed warpspec runs it",
            gen_path.display()
        ));
    }
    std::fs::remove_file(gen_path).map_err(|e| format!("remove {}: {e}", gen_path.display()))?;
    eprintln!("warpspec: removed {}", gen_path.display());
    Ok(())
}

/// An exclusive lock on the install directory's upgrade lock file, held until dropped; the
/// functions that change the install take it as proof. The file stays: removing it would let
/// a waiting upgrade and a new one each hold a lock
struct InstallLock {
    _file: std::fs::File,
}

impl InstallLock {
    fn acquire(dir: &Path) -> Result<Self, String> {
        let path = dir.join(LOCK_FILE);
        let file = std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .map_err(|e| format!("open {}: {e}", path.display()))?;
        file.lock()
            .map_err(|e| format!("lock {}: {e}", path.display()))?;
        Ok(Self { _file: file })
    }
}

/// Where the new release's warpspec gets its generator
#[derive(Debug, PartialEq, Eq)]
enum NewGenerator {
    /// The archive's tla-gpu-gen, which ran and reported the release's version
    Companion(PathBuf),
    /// The archive has no tla-gpu-gen and its warpspec reported a built-in generator
    Builtin,
}

/// A release archive's binaries, unpacked after its checksum matched, each run once
struct Release {
    bin: PathBuf,
    generator: NewGenerator,
}

/// Downloads `version`'s archive for `target`, checks it against the release's checksums,
/// unpacks it and runs the new warpspec's `--version`
fn fetch_release(
    source: &Source,
    version: &Version,
    target: Target,
    scratch: &download::TempDir,
) -> Result<Release, String> {
    let base = format!("{BIN}-{}-{}", version.tag(), target.triple());
    let archive = format!("{base}.{}", target.archive_ext());
    let expected = source.expected_digest(version, &base, &archive, scratch.path())?;
    let archive_path = scratch.path().join(&archive);
    eprintln!("warpspec: downloading {archive}");
    source.fetch(&source.asset_url(version, &archive), &archive_path)?;
    let actual = download::sha256_file(&archive_path)?;
    if actual != expected.to_string() {
        return Err(format!(
            "checksum mismatch for {archive}: expected {expected}, got {actual}; nothing was replaced"
        ));
    }

    let unpacked = scratch.path().join(format!("unpacked-{}", version.tag()));
    std::fs::create_dir_all(&unpacked)
        .map_err(|e| format!("create {}: {e}", unpacked.display()))?;
    extract(&archive_path, &unpacked)?;
    let exe = target.exe_suffix();
    let bin = archive_entry(&unpacked, &format!("{BIN}{exe}"), &archive)?
        .ok_or_else(|| format!("{archive} holds no {BIN}{exe}"))?;
    check_runs(&bin, BIN, version)?;
    let generator = match archive_entry(&unpacked, &format!("{GEN}{exe}"), &archive)? {
        Some(path) => {
            check_runs(&path, GEN, version)?;
            NewGenerator::Companion(path)
        }
        None if reports_builtin_generator(&bin) => NewGenerator::Builtin,
        None => {
            return Err(format!(
                "{archive} holds no {GEN}{exe}, but its warpspec still needs one; nothing was replaced"
            ));
        }
    };
    Ok(Release { bin, generator })
}

fn handle_legacy_gen(
    lock: &InstallLock,
    exe: &Path,
    gen_path: &Path,
    remove_flag: bool,
    prompt: &mut impl download::Prompt,
) -> Result<(), String> {
    let remove = match legacy_gen_choice(remove_flag, download::interactive()) {
        LegacyGen::Remove => true,
        LegacyGen::Ask => prompt.confirm(&format!(
            "The new warpspec no longer needs {}. Remove it?",
            gen_path.display()
        )),
        LegacyGen::Keep => false,
    };
    if remove {
        remove_companion(lock, exe, gen_path)?;
    } else {
        eprintln!(
            "warpspec: kept {}, which this release no longer needs; remove it with `warpspec upgrade --remove-legacy-gen` or by hand",
            gen_path.display()
        );
    }
    Ok(())
}

/// A staging directory in the system's temporary directory
fn scratch_dir() -> Result<download::TempDir, String> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-upgrade-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    std::fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    Ok(download::TempDir(dir))
}

/// The unpacked archive's entry `name`: a regular file, or none when the archive has no such
/// entry. A link, directory or anything else is an error, never read as the release leaving
/// the file out
fn archive_entry(dir: &Path, name: &str, archive: &str) -> Result<Option<PathBuf>, String> {
    let path = dir.join(name);
    match std::fs::symlink_metadata(&path) {
        Ok(m) if m.file_type().is_file() => Ok(Some(path)),
        Ok(_) => Err(format!(
            "{archive}'s {name} is not a regular file; nothing was replaced"
        )),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("read {}: {e}", path.display())),
    }
}

/// Unpacks a release archive; tar on Windows is the system's bsdtar, which reads .zip
fn extract(archive: &Path, into: &Path) -> Result<(), String> {
    let mut tar = if cfg!(windows) {
        std::env::var_os("SystemRoot")
            .map(|root| Path::new(&root).join("System32").join("tar.exe"))
            .filter(|p| p.is_file())
            .map_or_else(|| Command::new("tar"), Command::new)
    } else {
        Command::new("tar")
    };
    tar.arg("-xf").arg(archive).arg("-C").arg(into);
    let out = crate::proc::output(&mut tar).map_err(|e| format!("run tar: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "unpack {}: {}",
            archive.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ))
    }
}

/// Runs a new binary's `--version` before anything is replaced, so a binary that cannot run
/// here, or is another version than the tag, never lands
fn check_runs(bin: &Path, name: &str, want: &Version) -> Result<(), String> {
    make_executable(bin)?;
    let out = crate::proc::output(Command::new(bin).arg("--version"))
        .map_err(|e| format!("run the new {name}: {e}"))?;
    let text = String::from_utf8_lossy(&out.stdout);
    let reported = text
        .trim()
        .strip_prefix(name)
        .and_then(|rest| rest.strip_prefix(' '))
        .map(Version::parse);
    match reported {
        Some(Ok(v)) if out.status.success() && v == *want => Ok(()),
        _ => Err(format!(
            "the downloaded {name} reports {:?}, not {name} {want}; nothing was replaced",
            text.trim()
        )),
    }
}

/// Whether a new warpspec says its generator is built in. A warpspec from before the flag
/// fails it, and so counts as needing tla-gpu-gen
fn reports_builtin_generator(bin: &Path) -> bool {
    crate::proc::output(Command::new(bin).args(["upgrade", "--print-generator"])).is_ok_and(|out| {
        out.status.success()
            && String::from_utf8_lossy(&out.stdout).trim() == GeneratorKind::Builtin.marker()
    })
}

#[cfg(unix)]
fn make_executable(path: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755))
        .map_err(|e| format!("make {} executable: {e}", path.display()))
}

#[cfg(not(unix))]
fn make_executable(_: &Path) -> Result<(), String> {
    Ok(())
}

/// A file beside `dest` named `.<name>.<what>-<pid>`, which no other upgrade uses
fn sibling(dest: &Path, what: &str) -> PathBuf {
    let name = dest.file_name().unwrap_or_default().to_string_lossy();
    dest.with_file_name(format!(".{name}.{what}-{}", std::process::id()))
}

/// A new binary written, made executable and synced beside the one it replaces; removed when
/// dropped, which after a successful swap finds nothing left to remove
struct Staged {
    path: PathBuf,
    dest: PathBuf,
}

impl Staged {
    fn write(new: &Path, dest: &Path) -> Result<Self, String> {
        let staged = Self {
            path: sibling(dest, "upgrade"),
            dest: dest.to_path_buf(),
        };
        let write = || -> std::io::Result<()> {
            let mut from = std::fs::File::open(new)?;
            // a writable handle: Windows flushes a file only through one
            let mut to = std::fs::File::create(&staged.path)?;
            std::io::copy(&mut from, &mut to)?;
            to.sync_all()
        };
        write().map_err(|e| format!("write {}: {e}", staged.path.display()))?;
        make_executable(&staged.path)?;
        Ok(staged)
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// A staged binary moved into place, holding the old one until the upgrade commits or rolls back
struct Swapped {
    dest: PathBuf,
    /// The replaced binary, or none when `dest` did not exist
    backup: Option<PathBuf>,
}

impl Swapped {
    /// Unix renames over `dest` atomically; the old file stays reachable through a hard link
    /// (or a copy where links fail) so a rollback can put it back
    #[cfg(unix)]
    fn install(staged: &Staged) -> Result<Self, String> {
        let dest = &staged.dest;
        let backup = if dest.is_file() {
            let backup = sibling(dest, "previous");
            let _ = std::fs::remove_file(&backup);
            std::fs::hard_link(dest, &backup)
                .or_else(|_| std::fs::copy(dest, &backup).map(|_| ()))
                .map_err(|e| format!("keep a copy of {}: {e}", dest.display()))?;
            Some(backup)
        } else {
            None
        };
        if let Err(e) = std::fs::rename(&staged.path, dest) {
            if let Some(b) = &backup {
                let _ = std::fs::remove_file(b);
            }
            return Err(format!("replace {}: {e}", dest.display()));
        }
        Ok(Self {
            dest: dest.clone(),
            backup,
        })
    }

    /// Windows cannot rename over a running executable but can rename it away, so the old
    /// file moves to `<name>.old` (removed by the next upgrade) and the new one takes its name
    #[cfg(not(unix))]
    fn install(staged: &Staged) -> Result<Self, String> {
        let dest = &staged.dest;
        let old = dest.with_file_name(format!(
            "{}.old",
            dest.file_name().unwrap_or_default().to_string_lossy()
        ));
        // left by an earlier upgrade whose process has since exited
        let _ = std::fs::remove_file(&old);
        let backup = if dest.exists() {
            std::fs::rename(dest, &old)
                .map_err(|e| format!("move {} aside: {e}", dest.display()))?;
            Some(old)
        } else {
            None
        };
        if let Err(e) = std::fs::rename(&staged.path, dest) {
            if let Some(b) = &backup {
                let _ = std::fs::rename(b, dest);
            }
            return Err(format!("replace {}: {e}", dest.display()));
        }
        Ok(Self {
            dest: dest.clone(),
            backup,
        })
    }

    /// Puts the old binary back, or removes the new one when there was none
    fn rollback(self) -> Result<(), String> {
        let restored = match &self.backup {
            Some(b) => {
                if cfg!(not(unix)) {
                    let _ = std::fs::remove_file(&self.dest);
                }
                std::fs::rename(b, &self.dest)
            }
            None => std::fs::remove_file(&self.dest),
        };
        restored.map_err(|e| format!("restore {}: {e}", self.dest.display()))
    }

    /// Drops the old binary; on Windows a running one stays as `.old` until the next upgrade
    fn commit(self) {
        if let Some(b) = &self.backup {
            let _ = std::fs::remove_file(b);
        }
    }
}

/// Moves the staged generator, then warpspec, into place; when warpspec fails, the generator
/// is rolled back, so both old binaries stay
fn install_pair(generator: Option<Staged>, bin: Staged) -> Result<(), String> {
    let gen_swap = generator.as_ref().map(Swapped::install).transpose()?;
    match Swapped::install(&bin) {
        Ok(bin_swap) => {
            bin_swap.commit();
            if let Some(g) = gen_swap {
                g.commit();
            }
            Ok(())
        }
        Err(e) => match gen_swap.map(Swapped::rollback).transpose() {
            Ok(_) => Err(format!("{e}; nothing was replaced")),
            Err(r) => Err(format!("{e}; {r}, so tla-gpu-gen is from the new release")),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_order_as_semver() {
        let v = |s| Version::parse(s).unwrap();
        assert!(v("0.2.1") < v("v0.3.0"));
        assert!(v("0.3.0-rc.1") < v("0.3.0"));
        assert!(v("0.3.0-rc.2") < v("0.3.0-rc.10"));
        assert!(v("0.3.0-alpha") < v("0.3.0-beta"));
        assert!(v("0.3.0-rc.1") < v("0.3.0-rc.1.x"));
        assert_eq!(v("v1.2.3"), v("1.2.3"));
        assert_eq!(v("1.2.3").tag(), "v1.2.3");
        for bad in [
            "",
            "1.2",
            "1.2.3.4",
            "v1.x.3",
            "1.2.3-",
            "1.2.3-a..b",
            "1.2.3+build.1",
            "99.0.0-rc/name",
            "1.2.3 ",
            " 1.2.3",
            "01.2.3",
            "1.+2.3",
            "1.2.3-rc.01",
            "1.2.3-\"x",
            "vv1.2.3",
        ] {
            assert!(Version::parse(bad).is_err(), "{bad} parsed");
        }
        assert_eq!(status(&v("0.2.1"), &v("0.3.0")), Status::Available);
        assert_eq!(status(&v("0.3.0"), &v("0.3.0")), Status::UpToDate);
        assert_eq!(status(&v("0.4.0"), &v("0.3.0")), Status::Ahead);
    }

    #[test]
    fn checksums_parse_sha256sum_output() {
        let a = "a".repeat(64);
        let b = "0123456789abcdef".repeat(4);
        let text = format!("{a}  one.tar.gz\n{b} *two.zip\nnot a line\nshort  three\n");
        let sums = Checksums::parse(&text).unwrap();
        assert_eq!(sums.get("one.tar.gz").unwrap().to_string(), a);
        assert_eq!(sums.get("two.zip").unwrap().to_string(), b);
        assert!(sums.get("three").is_none());
        let clash = format!("{a}  x\n{b}  x\n");
        assert!(Checksums::parse(&clash).is_err());
    }

    #[test]
    fn owner_follows_the_real_path() {
        let cargo = [PathBuf::from("/home/u/.cargo/bin")];
        let owner = |d: &str| owner_of(Path::new(d), &cargo);
        assert_eq!(
            owner("/opt/homebrew/Cellar/warpspec/0.2.1/bin"),
            Owner::Homebrew
        );
        assert_eq!(
            owner("/home/linuxbrew/.linuxbrew/Cellar/warpspec/0.2.1/bin"),
            Owner::Homebrew
        );
        assert_eq!(
            owner("/usr/lib/node_modules/@warpspec/linux-x64-gnu"),
            Owner::Npm(NpmScope::Global)
        );
        assert_eq!(
            owner("/home/u/.npm/_npx/0123abcd/node_modules/@warpspec/linux-x64-gnu"),
            Owner::Npm(NpmScope::Npx)
        );
        assert_eq!(
            owner("/home/u/.cargo/bin"),
            Owner::Cargo {
                root: PathBuf::from("/home/u/.cargo")
            }
        );
        assert_eq!(owner("/home/u/.local/bin"), Owner::Standalone);

        // a project's own dependency, which has a package.json beside its node_modules
        let t = tempfile::tempdir().unwrap();
        let dir = t.path().join("app/node_modules/@warpspec/linux-x64-gnu");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(t.path().join("app/package.json"), "{}").unwrap();
        assert_eq!(
            owner_of(&dir, &[]),
            Owner::Npm(NpmScope::Local {
                project: t.path().join("app")
            })
        );
    }

    /// Each owner's command upgrades the install where it is
    #[cfg(unix)]
    #[test]
    fn upgrade_commands_name_the_install() {
        let git = "--git https://github.com/praveenperera/warpspec warpspec tla-gpu-gen";
        let cases = [
            (Owner::Standalone, None),
            (Owner::Homebrew, Some("brew upgrade warpspec".to_owned())),
            (
                Owner::Cargo {
                    root: PathBuf::from("/home/u/.cargo"),
                },
                Some(format!(
                    "cargo install --locked --force --root /home/u/.cargo {git}"
                )),
            ),
            (
                Owner::Cargo {
                    root: PathBuf::from("/opt/my tools/it's"),
                },
                Some(format!(
                    "cargo install --locked --force --root '/opt/my tools/it'\\''s' {git}"
                )),
            ),
            (
                Owner::Npm(NpmScope::Global),
                Some("npm install -g warpspec@latest".to_owned()),
            ),
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from("/srv/app"),
                }),
                Some("cd /srv/app && npm install warpspec@latest".to_owned()),
            ),
            (
                Owner::Npm(NpmScope::Npx),
                Some("npx warpspec@latest".to_owned()),
            ),
        ];
        for (owner, command) in cases {
            assert_eq!(owner.upgrade_command(), command, "{owner:?}");
        }
    }

    /// Only an installed warpspec that reports a built-in generator lets tla-gpu-gen go; one
    /// that fails the flag, as releases before it do, needs its companion
    #[cfg(unix)]
    #[test]
    fn companion_removed_only_beside_a_builtin_warpspec() {
        use std::os::unix::fs::PermissionsExt;
        let t = tempfile::tempdir().unwrap();
        let generator = t.path().join("tla-gpu-gen");
        let exe = t.path().join("warpspec");
        let lock = InstallLock::acquire(t.path()).unwrap();
        for (script, removed) in [
            ("echo 'generator: companion'", false),
            ("exit 2", false),
            ("echo 'generator: builtin'", true),
        ] {
            std::fs::write(&generator, "old").unwrap();
            std::fs::write(&exe, format!("#!/bin/sh\n{script}\n")).unwrap();
            std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).unwrap();
            let result = remove_companion(&lock, &exe, &generator);
            assert_eq!(result.is_ok(), removed, "{script}: {result:?}");
            assert_eq!(generator.exists(), !removed, "{script}");
        }
    }

    /// `--yes` never stands in for the removal flag or a terminal's answer
    #[test]
    fn legacy_gen_removed_only_on_request() {
        assert_eq!(legacy_gen_choice(true, false), LegacyGen::Remove);
        assert_eq!(legacy_gen_choice(false, true), LegacyGen::Ask);
        assert_eq!(legacy_gen_choice(false, false), LegacyGen::Keep);
    }

    /// A failure moving warpspec into place puts the old generator back, or removes the new one
    /// when there was none, so the two binaries never come from different releases
    #[cfg(unix)]
    #[test]
    fn failed_second_swap_keeps_both_old_binaries() {
        for had_gen in [true, false] {
            let t = tempfile::tempdir().unwrap();
            let new = t.path().join("new");
            let dir = t.path().join("bin");
            std::fs::create_dir_all(&new).unwrap();
            // a non-empty directory where warpspec goes: renaming a file over it fails
            std::fs::create_dir_all(dir.join("warpspec")).unwrap();
            std::fs::write(dir.join("warpspec/keep"), "old warpspec").unwrap();
            if had_gen {
                std::fs::write(dir.join("tla-gpu-gen"), "old gen").unwrap();
            }
            std::fs::write(new.join("tla-gpu-gen"), "new gen").unwrap();
            std::fs::write(new.join("warpspec"), "new warpspec").unwrap();

            let generator =
                Staged::write(&new.join("tla-gpu-gen"), &dir.join("tla-gpu-gen")).unwrap();
            let bin = Staged::write(&new.join("warpspec"), &dir.join("warpspec")).unwrap();
            let err = install_pair(Some(generator), bin).unwrap_err();
            assert!(err.contains("nothing was replaced"), "{err}");

            let mut names: Vec<_> = std::fs::read_dir(&dir)
                .unwrap()
                .map(|e| e.unwrap().file_name().into_string().unwrap())
                .collect();
            names.sort();
            if had_gen {
                assert_eq!(names, ["tla-gpu-gen", "warpspec"]);
                assert_eq!(
                    std::fs::read_to_string(dir.join("tla-gpu-gen")).unwrap(),
                    "old gen"
                );
            } else {
                assert_eq!(names, ["warpspec"]);
            }
            assert_eq!(
                std::fs::read_to_string(dir.join("warpspec/keep")).unwrap(),
                "old warpspec"
            );
        }
    }

    /// A link or directory named tla-gpu-gen in an archive is an error, not a release that
    /// dropped the generator
    #[cfg(unix)]
    #[test]
    fn non_file_archive_entries_are_refused() {
        let t = tempfile::tempdir().unwrap();
        std::fs::write(t.path().join("warpspec"), "bin").unwrap();
        std::os::unix::fs::symlink("/etc/passwd", t.path().join("tla-gpu-gen")).unwrap();
        std::fs::create_dir(t.path().join("dir")).unwrap();
        assert!(
            archive_entry(t.path(), "warpspec", "a.tar.gz")
                .unwrap()
                .is_some()
        );
        assert!(
            archive_entry(t.path(), "missing", "a.tar.gz")
                .unwrap()
                .is_none()
        );
        assert!(archive_entry(t.path(), "tla-gpu-gen", "a.tar.gz").is_err());
        assert!(archive_entry(t.path(), "dir", "a.tar.gz").is_err());
    }

    /// A `cargo install --root DIR` install is recognized by the records beside DIR/bin
    #[test]
    fn cargo_records_mark_a_custom_root() {
        let t = tempfile::tempdir().unwrap();
        let root = t.path().join("tools");
        std::fs::create_dir_all(root.join("bin")).unwrap();
        assert_eq!(owner_of(&root.join("bin"), &[]), Owner::Standalone);
        std::fs::write(
            root.join(".crates.toml"),
            "[v1]\n\"other 1.0.0\" = [\"other\"]\n",
        )
        .unwrap();
        assert_eq!(owner_of(&root.join("bin"), &[]), Owner::Standalone);
        std::fs::write(
            root.join(".crates.toml"),
            "[v1]\n\"warpspec 0.2.1\" = [\"tla-gpu-gen\", \"warpspec\"]\n",
        )
        .unwrap();
        assert_eq!(
            owner_of(&root.join("bin"), &[]),
            Owner::Cargo { root: root.clone() }
        );
        assert_eq!(owner_of(&root, &[]), Owner::Standalone);
    }

    /// This build runs tla-gpu-gen, so it never tells an older warpspec it may drop it
    #[test]
    fn this_build_needs_its_companion() {
        assert_eq!(THIS_GENERATOR, GeneratorKind::Companion);
        assert_ne!(
            GeneratorKind::Companion.marker(),
            GeneratorKind::Builtin.marker()
        );
    }

    #[test]
    fn every_release_target_names_its_archive() {
        let t = Target::current().expect("tests run on a release target");
        assert!(t.triple().contains('-'));
        assert_eq!(Target::WindowsX64.archive_ext(), "zip");
        assert_eq!(Target::MacArm64.archive_ext(), "tar.gz");
    }
}
