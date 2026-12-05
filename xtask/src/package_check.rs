//! `cargo xtask package-check`: whether each workspace crate would build from its own
//! `cargo package` tarball, with nothing from the rest of the repository around it.
//!
//! A crate passes when every internal path dependency also names a version, every source
//! file the tarball compiles includes only files inside the tarball, and the files stay
//! under crates.io's upload limit. Blockers the final rename and fold will remove are listed
//! in [`KNOWN_BLOCKERS`]; the check fails on a blocker that is not listed and on a listed
//! one that no longer occurs, so the list only shrinks

use std::collections::BTreeSet;
use std::fmt;
use std::path::{Component, Path, PathBuf};

use color_eyre::eyre::{Context, Result, bail, eyre};
use regex::Regex;
use serde::Deserialize;

use crate::util;

/// crates.io refuses a `.crate` file larger than this. The check sums the listed files
/// uncompressed, which bounds the compressed upload from above
pub const CRATES_IO_LIMIT: u64 = 10 << 20;

/// Out-of-crate includes left for the final rename and fold, as (crate, source file
/// relative to the crate, included path as written). Folding the backends into the
/// single `warpspec` crate puts model/ and host/'s shared files inside one crate root
pub const KNOWN_BLOCKERS: &[(&str, &str, &str)] = &[
    ("warpspec-cuda", "src/lib.rs", "../../host/src/memory.rs"),
    ("warpspec-cuda", "src/lib.rs", "../../model/cset.rs"),
    ("warpspec-cuda", "src/spill.rs", "../../model/spill.rs"),
    ("warpspec-metal", "src/lib.rs", "../../model/cset.rs"),
    ("warpspec-metal", "src/lib.rs", "../../host/src/memory.rs"),
    // the CLI depends on the unpackaged tla-gpu-host, so it keeps plain path dependencies
    // until the fold makes it the one published crate
    ("warpspec", "Cargo.toml", "tla-gpu-host"),
    ("warpspec", "Cargo.toml", "warpspec-cranelift"),
    ("warpspec", "Cargo.toml", "warpspec-cuda"),
    ("warpspec", "Cargo.toml", "warpspec-intern"),
    ("warpspec", "Cargo.toml", "warpspec-lir"),
    ("warpspec", "Cargo.toml", "warpspec-metal"),
    ("warpspec", "Cargo.toml", "warpspec-modules"),
    ("warpspec", "Cargo.toml", "warpspec-pcal"),
    ("warpspec", "Cargo.toml", "warpspec-syntax"),
    ("warpspec", "Cargo.toml", "warpspec-trace"),
];

/// Why a crate's tarball would not build on its own
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Blocker {
    /// A source file includes a path outside the crate root
    OutsideCrate {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// Test or example code includes a path outside the tarball: the crate builds, but its
    /// tests do not run from the tarball alone
    TestOnly {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// A source file includes a path inside the crate that the tarball leaves out
    NotPackaged {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// A path dependency with no version, which `cargo package` refuses
    Unversioned {
        /// The dependency's package name
        dependency: String,
    },
    /// The listed files add up past crates.io's limit
    TooLarge {
        /// Their total size in bytes
        bytes: u64,
    },
}

impl Blocker {
    /// The key [`KNOWN_BLOCKERS`] lists this blocker under, if it is one that list can hold
    fn known_key(&self) -> Option<(String, String)> {
        match self {
            Self::OutsideCrate { file, target, .. } => {
                Some((file.display().to_string(), target.clone()))
            }
            Self::Unversioned { dependency } => Some(("Cargo.toml".to_owned(), dependency.clone())),
            Self::TestOnly { .. } | Self::NotPackaged { .. } | Self::TooLarge { .. } => None,
        }
    }
}

impl fmt::Display for Blocker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutsideCrate { file, line, target } => write!(
                f,
                "{}:{line} includes {target}, outside the crate",
                file.display()
            ),
            Self::NotPackaged { file, line, target } => write!(
                f,
                "{}:{line} includes {target}, which the package leaves out",
                file.display()
            ),
            Self::TestOnly { file, line, target } => write!(
                f,
                "{}:{line} (test code) includes {target}, outside the package",
                file.display()
            ),
            Self::Unversioned { dependency } => {
                write!(f, "path dependency {dependency} has no version")
            }
            Self::TooLarge { bytes } => write!(
                f,
                "{bytes} bytes of files, over crates.io's {CRATES_IO_LIMIT}"
            ),
        }
    }
}

/// One crate's result
#[derive(Debug)]
pub struct CrateReport {
    /// The package name
    pub name: String,
    /// The packaged files' total size in bytes
    pub bytes: u64,
    /// How many files the tarball holds
    pub files: usize,
    /// Everything that keeps the tarball from building on its own
    pub blockers: Vec<Blocker>,
}

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
    workspace_members: Vec<String>,
}

#[derive(Deserialize)]
struct Package {
    id: String,
    name: String,
    manifest_path: PathBuf,
    dependencies: Vec<Dependency>,
}

#[derive(Deserialize)]
struct Dependency {
    name: String,
    req: String,
    path: Option<PathBuf>,
}

/// Checks every workspace member, prints a line per crate and per blocker, and returns
/// whether the blockers match [`KNOWN_BLOCKERS`] exactly. `verbose` also lists each test
/// include that reaches outside its package
pub fn run(root: &Path, verbose: bool) -> Result<bool> {
    let reports = check_workspace(root)?;
    let mut ok = true;
    let mut seen = BTreeSet::new();
    for report in &reports {
        println!(
            "{}: {} files, {} KiB",
            report.name,
            report.files,
            report.bytes.div_ceil(1024)
        );
        let (tests, blockers): (Vec<&Blocker>, Vec<&Blocker>) = report
            .blockers
            .iter()
            .partition(|b| matches!(b, Blocker::TestOnly { .. }));
        if !tests.is_empty() {
            // the crate still builds; only `cargo test` from the tarball needs the repository
            println!(
                "  {} test or example includes reach outside the package (--verbose lists them)",
                tests.len()
            );
            if verbose {
                for blocker in tests {
                    println!("    {blocker}");
                }
            }
        }
        for blocker in blockers {
            let known = blocker.known_key().filter(|(file, target)| {
                KNOWN_BLOCKERS
                    .iter()
                    .any(|&(c, f, t)| c == report.name && f == file && t == target)
            });
            match known {
                Some((file, target)) => {
                    println!("  known: {blocker}");
                    seen.insert((report.name.clone(), file, target));
                }
                None => {
                    println!("  BLOCKER: {blocker}");
                    ok = false;
                }
            }
        }
    }
    for &(name, file, target) in KNOWN_BLOCKERS {
        let key = (name.to_owned(), file.to_owned(), target.to_owned());
        if !seen.contains(&key) {
            println!("stale known blocker, remove it from KNOWN_BLOCKERS: {name} {file} {target}");
            ok = false;
        }
    }
    Ok(ok)
}

/// Each workspace member's report, in name order
pub fn check_workspace(root: &Path) -> Result<Vec<CrateReport>> {
    let output = util::cargo()
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .current_dir(root)
        .output()
        .wrap_err("running cargo metadata")?;
    if !output.status.success() {
        bail!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let metadata: Metadata =
        serde_json::from_slice(&output.stdout).wrap_err("parsing cargo metadata")?;
    let members: BTreeSet<&str> = metadata
        .workspace_members
        .iter()
        .map(String::as_str)
        .collect();
    let mut reports = metadata
        .packages
        .iter()
        .filter(|p| members.contains(p.id.as_str()))
        .map(|p| check_crate(root, p))
        .collect::<Result<Vec<_>>>()?;
    reports.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(reports)
}

fn check_crate(root: &Path, package: &Package) -> Result<CrateReport> {
    let dir = package
        .manifest_path
        .parent()
        .ok_or_else(|| eyre!("{} has no directory", package.manifest_path.display()))?;
    let listed = list_files(root, &package.name)?;

    let mut blockers: Vec<Blocker> = package
        .dependencies
        .iter()
        .filter(|d| d.path.is_some() && d.req == "*")
        .map(|d| Blocker::Unversioned {
            dependency: d.name.clone(),
        })
        .collect();

    let mut bytes = 0;
    for file in &listed {
        // cargo writes Cargo.toml.orig, Cargo.lock and .cargo_vcs_info.json into the
        // tarball itself; only files on disk are counted
        if let Ok(meta) = std::fs::metadata(dir.join(file)) {
            bytes += meta.len();
        }
    }
    if bytes > CRATES_IO_LIMIT {
        blockers.push(Blocker::TooLarge { bytes });
    }

    for file in listed.iter().filter(|f| is_rust(f)) {
        let Ok(text) = std::fs::read_to_string(dir.join(file)) else {
            continue;
        };
        blockers.extend(include_blockers(file, &text, &listed));
    }
    blockers.sort();
    blockers.dedup();

    Ok(CrateReport {
        name: package.name.clone(),
        bytes,
        files: listed.len(),
        blockers,
    })
}

fn is_rust(file: &Path) -> bool {
    file.extension().is_some_and(|e| e == "rs")
}

/// The files `cargo package` would put in `name`'s tarball, relative to its root
fn list_files(root: &Path, name: &str) -> Result<BTreeSet<PathBuf>> {
    let output = util::cargo()
        .args(["package", "--list", "--allow-dirty", "-p", name])
        .current_dir(root)
        .output()
        .wrap_err_with(|| format!("running cargo package --list -p {name}"))?;
    if !output.status.success() {
        bail!(
            "cargo package --list -p {name} failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    Ok(String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|l| !l.is_empty())
        .map(PathBuf::from)
        .collect())
}

/// The includes in `text`, the source of the packaged file `file`, that point outside the
/// crate or at a file `listed` leaves out. Covers `#[path]`, `include!`, `include_str!`
/// and `include_bytes!` with a literal path, and `CARGO_MANIFEST_DIR` joined with `..`
pub fn include_blockers(file: &Path, text: &str, listed: &BTreeSet<PathBuf>) -> Vec<Blocker> {
    let literal = Regex::new(r#"(?:#\[path\s*=\s*|\binclude(?:_str|_bytes)?!\s*\(\s*)"([^"]+)""#)
        .expect("valid regex");
    let manifest_up = Regex::new(r#"CARGO_MANIFEST_DIR.*?"(/?\.\./[^"]*)""#).expect("valid regex");
    let base = file.parent().unwrap_or(Path::new(""));
    let test_file = is_test_file(file);
    // this repository keeps a file's inline test module last, so every line after its
    // `#[cfg(test)]` is test code
    let lines: Vec<&str> = text.lines().collect();
    let tests_from = lines
        .windows(2)
        .position(|w| w[0].starts_with("#[cfg(test)]") && w[1].trim_end().ends_with('{'))
        .unwrap_or(lines.len());

    let mut out = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let line_no = index + 1;
        let in_test = test_file || index >= tests_from;
        let outside = |target: String| {
            if in_test {
                Blocker::TestOnly {
                    file: file.to_path_buf(),
                    line: line_no,
                    target,
                }
            } else {
                Blocker::OutsideCrate {
                    file: file.to_path_buf(),
                    line: line_no,
                    target,
                }
            }
        };
        for capture in literal.captures_iter(line) {
            let target = capture[1].to_owned();
            match normalize(&base.join(&target)) {
                None => out.push(outside(target)),
                Some(inside) if !listed.contains(&inside) && !in_test => {
                    out.push(Blocker::NotPackaged {
                        file: file.to_path_buf(),
                        line: line_no,
                        target,
                    })
                }
                Some(_) => {}
            }
        }
        for capture in manifest_up.captures_iter(line) {
            out.push(outside(capture[1].to_owned()));
        }
    }
    out
}

/// Whether `file` holds only test, example or bench code: a target under tests/, examples/
/// or benches/, or a module file named `tests` or under a `tests` directory
fn is_test_file(file: &Path) -> bool {
    let dirs = file.parent().into_iter().flat_map(Path::components);
    dirs.into_iter().any(|c| {
        matches!(c, Component::Normal(part) if part == "tests" || part == "examples" || part == "benches")
    }) || file.file_stem().is_some_and(|stem| stem == "tests")
}

/// `path` with `.` and `..` resolved, or `None` when it climbs above its start
fn normalize(path: &Path) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    return None;
                }
            }
            Component::Normal(part) => out.push(part),
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flags_includes_outside_the_crate_or_left_out() {
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/kept.rs", "cu/prelude.cuh"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let text = r#"
#[path = "../../model/cset.rs"]
mod cset;
#[path = "kept.rs"]
mod kept;
pub const P: &str = include_str!("../cu/prelude.cuh");
pub const Q: &str = include_str!("../cu/missing.cuh");
let d = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");

#[cfg(test)]
mod tests {
    const F: &str = include_str!("../../model/gen/trace_pruned.rs");
}
"#;
        let found = include_blockers(Path::new("src/lib.rs"), text, &listed);
        assert_eq!(
            found,
            vec![
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 2,
                    target: "../../model/cset.rs".to_owned(),
                },
                Blocker::NotPackaged {
                    file: PathBuf::from("src/lib.rs"),
                    line: 7,
                    target: "../cu/missing.cuh".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 8,
                    target: "/../specs/regress".to_owned(),
                },
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 12,
                    target: "../../model/gen/trace_pruned.rs".to_owned(),
                },
            ]
        );
        let in_tests_dir = include_blockers(
            Path::new("tests/live.rs"),
            r#"#[path = "../../model/gen/live_weak.rs"]"#,
            &listed,
        );
        assert_eq!(
            in_tests_dir,
            vec![Blocker::TestOnly {
                file: PathBuf::from("tests/live.rs"),
                line: 1,
                target: "../../model/gen/live_weak.rs".to_owned(),
            }]
        );
    }
}
