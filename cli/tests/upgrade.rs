//! `warpspec upgrade` against a release served from a local HTTP server: a copy of the built
//! warpspec runs from a temporary install directory, so the upgrade replaces the copy, never
//! the binary cargo built
#![cfg(unix)]

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::net::TcpListener;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Arc, Mutex};

use sha2::{Digest, Sha256};

/// The installed version, which every test compares the served release with
const INSTALLED: &str = env!("CARGO_PKG_VERSION");

/// A release asset server: GET `/repo/releases/latest` and `/download/<tag>/<asset>`
struct Server {
    base: String,
    files: Arc<Mutex<HashMap<String, Vec<u8>>>>,
    requests: Arc<Mutex<Vec<String>>>,
}

impl Server {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind a local port");
        let base = format!("http://{}", listener.local_addr().unwrap());
        let files: Arc<Mutex<HashMap<String, Vec<u8>>>> = Arc::default();
        let requests: Arc<Mutex<Vec<String>>> = Arc::default();
        let (f, r) = (files.clone(), requests.clone());
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { continue };
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut first = String::new();
                if reader.read_line(&mut first).is_err() {
                    continue;
                }
                loop {
                    let mut line = String::new();
                    if reader.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" {
                        break;
                    }
                }
                let path = first.split_whitespace().nth(1).unwrap_or("").to_owned();
                r.lock().unwrap().push(path.clone());
                let body = f.lock().unwrap().get(&path).cloned();
                let head = match &body {
                    Some(b) => format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                        b.len()
                    ),
                    None => {
                        "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                            .to_owned()
                    }
                };
                let _ = stream.write_all(head.as_bytes());
                if let Some(b) = body {
                    let _ = stream.write_all(&b);
                }
            }
        });
        Self {
            base,
            files,
            requests,
        }
    }

    fn put(&self, path: &str, body: impl Into<Vec<u8>>) {
        self.files
            .lock()
            .unwrap()
            .insert(path.to_owned(), body.into());
    }

    fn latest(&self, tag: &str) {
        self.put(
            "/repo/releases/latest",
            format!(r#"{{"tag_name":"{tag}","draft":false}}"#),
        );
    }

    fn requested(&self, suffix: &str) -> bool {
        self.requests
            .lock()
            .unwrap()
            .iter()
            .any(|p| p.ends_with(suffix))
    }
}

fn triple() -> &'static str {
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "x86_64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "aarch64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "aarch64-apple-darwin"
    } else {
        "x86_64-apple-darwin"
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// A script standing in for a release's binary: it reports `version` as clap does
fn fake_binary(name: &str, version: &str) -> String {
    format!("#!/bin/sh\necho \"{name} {version}\"\n")
}

/// What a published archive holds under the name tla-gpu-gen
#[derive(Clone, Copy)]
enum Gen {
    Shipped,
    Omitted,
    /// A symbolic link, which is neither a generator nor its absence
    Link,
}

/// Publishes `tag` for this target: a .tar.gz holding a fake warpspec and `generator`, and
/// SHA256SUMS.txt listing it. Returns the archive's bytes
fn publish(server: &Server, work: &Path, tag: &str, generator: Gen) -> Vec<u8> {
    let version = tag.trim_start_matches('v');
    let stage = work.join(format!("stage-{tag}"));
    std::fs::create_dir_all(&stage).unwrap();
    let mut members = vec!["warpspec"];
    write_exe(&stage.join("warpspec"), &fake_binary("warpspec", version));
    match generator {
        Gen::Shipped => {
            write_exe(
                &stage.join("tla-gpu-gen"),
                &fake_binary("tla-gpu-gen", version),
            );
            members.push("tla-gpu-gen");
        }
        Gen::Omitted => {}
        Gen::Link => {
            std::os::unix::fs::symlink("warpspec", stage.join("tla-gpu-gen")).unwrap();
            members.push("tla-gpu-gen");
        }
    }
    let name = format!("warpspec-{tag}-{}.tar.gz", triple());
    let archive = work.join(&name);
    let st = Command::new("tar")
        .arg("-czf")
        .arg(&archive)
        .arg("-C")
        .arg(&stage)
        .args(&members)
        .status()
        .expect("run tar");
    assert!(st.success());
    let bytes = std::fs::read(&archive).unwrap();
    server.put(&format!("/download/{tag}/{name}"), bytes.clone());
    server.put(
        &format!("/download/{tag}/SHA256SUMS.txt"),
        format!(
            "{}  warpspec-{tag}-other-target.zip\n{}  {name}\n",
            "0".repeat(64),
            sha256_hex(&bytes)
        ),
    );
    bytes
}

fn write_exe(path: &Path, text: &str) {
    std::fs::write(path, text).unwrap();
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
}

/// A copy of the built warpspec in `dir`, which the upgrade then replaces
fn install(dir: &Path) -> PathBuf {
    std::fs::create_dir_all(dir).unwrap();
    let exe = dir.join("warpspec");
    // a hard link costs nothing; the upgrade renames over the name, never writes through it
    if std::fs::hard_link(env!("CARGO_BIN_EXE_warpspec"), &exe).is_err() {
        std::fs::copy(env!("CARGO_BIN_EXE_warpspec"), &exe).unwrap();
    }
    exe
}

fn upgrade(server: &Server, exe: &Path, home: &Path, args: &[&str]) -> Output {
    Command::new(exe)
        .arg("upgrade")
        .args(args)
        .env("WARPSPEC_UPGRADE_API", format!("{}/repo", server.base))
        .env(
            "WARPSPEC_UPGRADE_DOWNLOAD",
            format!("{}/download", server.base),
        )
        .env("HOME", home)
        .env("CARGO_HOME", home.join(".cargo"))
        .env("CI", "true")
        .output()
        .expect("run warpspec upgrade")
}

fn text(out: &Output) -> String {
    format!(
        "status {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn tmp() -> tempfile::TempDir {
    // beside the built binary, on the same filesystem, so `install` can hard link it
    tempfile::tempdir_in(env!("CARGO_TARGET_TMPDIR")).unwrap()
}

#[test]
fn check_reports_without_touching_the_install() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();

    server.latest("v99.0.0");
    let out = upgrade(&server, &exe, t.path(), &["--check"]);
    assert!(out.status.success(), "{}", text(&out));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains(&format!(
            "warpspec v99.0.0 is available (installed: {INSTALLED})"
        )),
        "{}",
        text(&out)
    );
    assert!(stdout.contains("upgrade with: warpspec upgrade"));
    assert!(
        !server.requested(".tar.gz"),
        "--check downloaded an archive"
    );

    server.latest(&format!("v{INSTALLED}"));
    let out = upgrade(&server, &exe, t.path(), &["--check"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        format!("warpspec {INSTALLED} is up to date")
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    assert_eq!(std::fs::read_dir(t.path().join("bin")).unwrap().count(), 1);
}

#[test]
fn verified_release_replaces_both_binaries() {
    let server = Server::start();
    let t = tmp();
    let bin = t.path().join("bin");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "old generator");
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);

    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        fake_binary("tla-gpu-gen", "99.0.0")
    );
    let mode = std::fs::metadata(&exe).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o755);
    // nothing staged is left behind
    let mut names: Vec<_> = std::fs::read_dir(&bin)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    assert_eq!(names, ["tla-gpu-gen", "warpspec"]);

    // the replaced binary runs as the new release
    let out = Command::new(&exe).arg("--version").output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "warpspec 99.0.0"
    );
}

#[test]
fn already_latest_downloads_nothing() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();
    server.latest(&format!("v{INSTALLED}"));
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stdout).contains("is up to date"));
    assert!(!server.requested("SHA256SUMS.txt"));
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

#[test]
fn tampered_archive_leaves_the_install_alone() {
    let server = Server::start();
    let t = tmp();
    let bin = t.path().join("bin");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "old generator");
    let before = std::fs::read(&exe).unwrap();
    server.latest("v99.0.0");
    let mut bytes = publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    // a flipped byte after the checksums were published
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff;
    server.put(
        &format!("/download/v99.0.0/warpspec-v99.0.0-{}.tar.gz", triple()),
        bytes,
    );

    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("checksum mismatch"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        "old generator"
    );
}

#[test]
fn archive_missing_from_the_checksums_is_refused() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    server.put(
        "/download/v99.0.0/SHA256SUMS.txt",
        format!("{}  something-else.tar.gz\n", "1".repeat(64)),
    );
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("SHA256SUMS.txt of v99.0.0 lists no"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

/// A release from before SHA256SUMS.txt is checked against its archive's own .sha256
#[test]
fn older_release_checks_its_own_sha256() {
    let server = Server::start();
    let t = tmp();
    let exe = install(&t.path().join("bin"));
    let bytes = publish(&server, t.path(), "v0.0.1", Gen::Shipped);
    server
        .files
        .lock()
        .unwrap()
        .remove("/download/v0.0.1/SHA256SUMS.txt");
    let base = format!("warpspec-v0.0.1-{}", triple());
    server.put(
        &format!("/download/v0.0.1/{base}.sha256"),
        format!("{}  {base}.tar.gz\n", sha256_hex(&bytes)),
    );
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--version", "0.0.1"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "0.0.1")
    );
}

#[test]
fn legacy_generator_is_kept_unless_asked() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    // the release after the fold ships warpspec alone
    publish(&server, t.path(), "v99.0.0", Gen::Omitted);

    let bin = t.path().join("kept");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "legacy generator");
    // --yes skips the confirmation but never removes the generator
    let out = upgrade(&server, &exe, t.path(), &["--yes"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        "legacy generator"
    );
    assert!(String::from_utf8_lossy(&out.stderr).contains("--remove-legacy-gen"));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );

    let bin = t.path().join("removed");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "legacy generator");
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--remove-legacy-gen"]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(!bin.join("tla-gpu-gen").exists());
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );
}

/// While a release still ships tla-gpu-gen, warpspec runs it, so the flag never removes it
#[test]
fn shipped_generator_is_never_removed() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    let bin = t.path().join("bin");
    let exe = install(&bin);
    write_exe(&bin.join("tla-gpu-gen"), "old generator");
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--remove-legacy-gen"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        fake_binary("tla-gpu-gen", "99.0.0")
    );
}

#[test]
fn package_manager_installs_get_their_own_command() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);

    let cases = [
        (
            t.path().join("Cellar/warpspec/0.2.1/bin"),
            "brew upgrade warpspec",
        ),
        (
            t.path().join(".cargo/bin"),
            "cargo install --locked --force",
        ),
        (
            t.path().join("lib/node_modules/@warpspec/linux-x64-gnu"),
            "npm install -g warpspec@latest",
        ),
    ];
    for (dir, command) in cases {
        let exe = install(&dir);
        let before = std::fs::read(&exe).unwrap();
        let out = upgrade(&server, &exe, t.path(), &["--yes"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(command),
            "{}",
            text(&out)
        );
        assert_eq!(std::fs::read(&exe).unwrap(), before);

        let out = upgrade(&server, &exe, t.path(), &["--check"]);
        assert!(out.status.success(), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stdout).contains(&format!("upgrade with: {command}")),
            "{}",
            text(&out)
        );
    }

    // a symlink into the Cellar, as brew links bin/warpspec, is judged by its target
    let link_dir = t.path().join("linked-bin");
    std::fs::create_dir_all(&link_dir).unwrap();
    let link = link_dir.join("warpspec");
    std::os::unix::fs::symlink(t.path().join("Cellar/warpspec/0.2.1/bin/warpspec"), &link).unwrap();
    let out = upgrade(&server, &link, t.path(), &["--yes"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stderr).contains("brew upgrade warpspec"));
    assert!(
        std::fs::symlink_metadata(&link)
            .unwrap()
            .file_type()
            .is_symlink()
    );

    // --force replaces a cargo install, never a Homebrew one
    let exe = t.path().join(".cargo/bin/warpspec");
    let out = upgrade(&server, &exe, t.path(), &["--yes", "--force"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        std::fs::read_to_string(&exe).unwrap(),
        fake_binary("warpspec", "99.0.0")
    );
    let out = upgrade(&server, &link, t.path(), &["--yes", "--force"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
}

/// `--remove-legacy-gen` on an install at the latest release removes the generator only once
/// that release's verified archive shows it ships none
#[test]
fn legacy_generator_removed_at_the_current_version() {
    let server = Server::start();
    let t = tmp();
    let tag = format!("v{INSTALLED}");
    server.latest(&tag);
    publish(&server, t.path(), &tag, Gen::Omitted);
    let bin = t.path().join("bin");
    let exe = install(&bin);
    let before = std::fs::read(&exe).unwrap();
    write_exe(&bin.join("tla-gpu-gen"), "legacy generator");

    let out = upgrade(&server, &exe, t.path(), &["--remove-legacy-gen"]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(!bin.join("tla-gpu-gen").exists(), "{}", text(&out));
    assert_eq!(std::fs::read(&exe).unwrap(), before);

    // a current release that still ships the generator keeps it, and says so
    let server = Server::start();
    server.latest(&tag);
    publish(&server, &t.path().join("shipped"), &tag, Gen::Shipped);
    write_exe(&bin.join("tla-gpu-gen"), "generator");
    let out = upgrade(&server, &exe, t.path(), &["--remove-legacy-gen"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stderr).contains("still ships it"));
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        "generator"
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}

/// A tla-gpu-gen entry that is a link is refused before anything changes, never read as a
/// release without a generator that `--remove-legacy-gen` may act on
#[test]
fn linked_generator_entry_is_refused() {
    let server = Server::start();
    let t = tmp();
    server.latest("v99.0.0");
    publish(&server, t.path(), "v99.0.0", Gen::Link);
    let bin = t.path().join("bin");
    let exe = install(&bin);
    let before = std::fs::read(&exe).unwrap();
    write_exe(&bin.join("tla-gpu-gen"), "old generator");

    let out = upgrade(&server, &exe, t.path(), &["--yes", "--remove-legacy-gen"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("tla-gpu-gen is not a regular file"),
        "{}",
        text(&out)
    );
    assert_eq!(std::fs::read(&exe).unwrap(), before);
    assert_eq!(
        std::fs::read_to_string(bin.join("tla-gpu-gen")).unwrap(),
        "old generator"
    );
}

/// A tag with build metadata names no release asset, so it is refused rather than fetched as
/// the release without it
#[test]
fn tag_with_build_metadata_is_refused() {
    let server = Server::start();
    let t = tmp();
    publish(&server, t.path(), "v99.0.0", Gen::Shipped);
    let exe = install(&t.path().join("bin"));
    let before = std::fs::read(&exe).unwrap();
    let out = upgrade(
        &server,
        &exe,
        t.path(),
        &["--yes", "--version", "v99.0.0+build.1"],
    );
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(String::from_utf8_lossy(&out.stderr).contains("is not a version"));
    assert!(!server.requested(".tar.gz"));
    assert_eq!(std::fs::read(&exe).unwrap(), before);
}
