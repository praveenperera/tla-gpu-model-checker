//! The host driver, shared model and kernel sources embedded at build time (build.rs),
//! written out under the cache so `warpspec` needs no repository checkout to compile a runner

use std::path::{Path, PathBuf};

use color_eyre::eyre::{Result, WrapErr, eyre};

use crate::cache::Cache;

include!(concat!(env!("OUT_DIR"), "/runtime_files.rs"));

/// Hash of every embedded file and its path: the runtime tree's directory name, and part of
/// every model's cache key, so a changed driver never reuses a runner built from the old one.
/// build.rs computes it, so naming the runtime costs a check nothing
pub fn hash() -> &'static str {
    HASH
}

/// Why this build cannot check specs: a packaged crate built outside the repository embeds no
/// runtime sources
pub const NOT_EMBEDDED: &str = "this warpspec was built from a packaged crate without the runtime sources; install a release binary (https://github.com/praveenperera/warpspec/releases) or build from the repository";

/// Whether this build embedded the runtime sources every check writes into the cache, or why
/// not; `check` and `doctor` both ask this
pub fn embedded() -> Result<(), &'static str> {
    if EMBEDDED { Ok(()) } else { Err(NOT_EMBEDDED) }
}

/// A directory holding the embedded files in the repository's layout
#[derive(Clone, Debug)]
pub struct Tree {
    pub root: PathBuf,
}

impl Tree {
    pub fn host_dir(&self) -> PathBuf {
        self.root.join("host")
    }

    pub fn kernels_dir(&self) -> PathBuf {
        self.root.join("kernels")
    }
}

/// The shared tree under `runtime/<hash>/`: the embedded files except the GPU kernels,
/// which only a GPU build reads, from its own full copy (`write_into`)
#[derive(Clone, Debug)]
pub struct SharedTree {
    pub root: PathBuf,
}

impl SharedTree {
    pub fn host_dir(&self) -> PathBuf {
        self.root.join("host")
    }
}

/// The generator's bundled modules (TLC's Bags) under `bundled/<hash>/`, apart from the shared
/// tree so a check that builds no runner with rustc writes only them
#[derive(Clone, Debug)]
pub struct Bundled {
    pub root: PathBuf,
}

impl Bundled {
    /// The directory passed as the generator's last `--lib`, so an installed generator finds
    /// the modules without its source directory
    pub fn modules_dir(&self) -> PathBuf {
        self.root.join("gen/modules")
    }
}

/// Embedded contents of the bundled TLA+ module `name` under `gen/modules/`, if any
pub fn bundled_module_contents(name: &str) -> Option<&'static str> {
    BUNDLED_FILES.iter().find_map(|(rel, contents)| {
        (rel.strip_prefix("gen/modules/") == Some(name)).then_some(*contents)
    })
}

/// Whether `name` is a bundled TLA+ module embedded under `gen/modules/`
pub fn is_bundled_module(name: &str) -> bool {
    bundled_module_contents(name).is_some()
}

/// Whether the shared tree holds the embedded file `rel`
fn shared_file(rel: &str) -> bool {
    !rel.starts_with("kernels/")
}

/// Whether the bundled tree holds the embedded file `rel`
fn bundled_file(rel: &str) -> bool {
    rel.starts_with("gen/modules/")
}

/// The driver sources' directory in the shared tree `shared` writes, known before the tree is,
/// so a runner's cache key, which reads the cargo config a build there would, needs no tree
pub fn shared_host_dir(cache: &Cache) -> PathBuf {
    cache.runtime_dir(hash()).join("host")
}

/// The shared tree under `runtime/<hash>/`, written once, which the rustc runner builds read
pub fn shared(cache: &Cache) -> Result<SharedTree> {
    let hash = hash();
    let root = cache.runtime_dir(hash);
    ensure_tree(cache, crate::cache::RUNTIME, hash, shared_file)?;
    Ok(SharedTree { root })
}

/// The generator's bundled modules under `bundled/<hash>/`, written once
pub fn bundled(cache: &Cache) -> Result<Bundled> {
    let hash = hash();
    let root = cache.bundled_dir(hash);
    ensure_tree(cache, crate::cache::BUNDLED, hash, bundled_file)?;
    Ok(Bundled { root })
}

/// Installs the tree at `<cache.root>/<top>/<hash>/` unless it is complete, marking it used by
/// this session so its own trim keeps it, and noting the write when it installed one. Under
/// `--no-cache` the session never trims, so installing a shared dependency there evicts nothing
fn ensure_tree(cache: &Cache, top: &str, hash: &str, keep: impl Fn(&str) -> bool) -> Result<()> {
    let root = cache.root.join(top).join(hash);
    cache.protect(&root);
    if is_complete(&cache.root, top, hash) {
        return Ok(());
    }

    // serialize concurrent repairs of one runtime hash so a process that saw a pruned tree
    // before another finished installing it never moves the new tree aside. std locks with
    // flock on Linux and macOS and LockFileEx on Windows, each held per open file, so threads
    // of one process that each open the lock exclude each other too
    let _lock = cache.runtime_lock(hash)?;
    install(cache, top, hash, keep, |_| {})?;
    cache.note_write();
    Ok(())
}

/// The state of this binary's `runtime/<hash>/` or `bundled/<hash>/` tree in a cache layout, as
/// the check that installs it would find it, read without changing anything
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeHealth {
    /// Finished: a check uses it as it is
    Complete,
    /// Absent, or incomplete with only unmodified embedded files in it: a check installs it
    Repairable,
    /// A symlink or non-directory, or a tree holding an edited embedded file, a foreign file, a
    /// symlink or a special file: every check that needs it stops with this error and keeps it
    Refused(String),
}

/// The health of this binary's `top` tree (`runtime` or `bundled`) under the layout `layout`,
/// by the same rules [`shared`] and [`bundled`] install it by, without writing, locking or
/// moving anything
pub fn tree_health(layout: &Path, top: &str) -> TreeHealth {
    let hash = hash();
    let keep: fn(&str) -> bool = match top {
        crate::cache::RUNTIME => shared_file,
        crate::cache::BUNDLED => bundled_file,
        _ => return TreeHealth::Refused(format!("{top} holds no embedded tree")),
    };
    if is_complete(layout, top, hash) {
        return TreeHealth::Complete;
    }
    let root = layout.join(top).join(hash);
    match std::fs::symlink_metadata(&root) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return TreeHealth::Repairable,
        Err(e) => return TreeHealth::Refused(format!("read {}: {e}", root.display())),
        Ok(_) => {}
    }
    // a check reaches the tree only through real area directories
    if let Err(e) = warpspec_cachefile::verify_real_dir_under(layout, Path::new(top)) {
        return TreeHealth::Refused(format!("{}: {e}", layout.join(top).display()));
    }
    match verify_replaceable_incomplete_tree(&root, hash, &keep) {
        Ok(()) => TreeHealth::Repairable,
        Err(e) => TreeHealth::Refused(format!("{e:#}")),
    }
}

/// Whether `<layout>/<top>/<hash>/` holds a finished tree: anchored at `layout` without
/// following symlinks, with `.complete` equal to `hash`, and holding exactly the embedded files
/// of `top`'s tree and nothing else. A check hands the bundled modules to the generator as a
/// library directory, so an extra module, a symlink to one outside the cache, or an edited one
/// would change what it loads; such a tree is not finished, and `install` refuses to replace
/// it rather than delete what it holds. Bundled files must match their embedded contents;
/// runtime files must match their embedded sizes, since reading the whole embedded runtime
/// source on every warm check costs about 1.4 MiB of peak RSS
fn is_complete(layout: &Path, top: &str, hash: &str) -> bool {
    use std::io::Read;
    let rel = Path::new(top).join(hash).join(".complete");
    let Ok(mut file) = warpspec_cachefile::open_regular_under(layout, &rel) else {
        return false;
    };
    let Ok(meta) = file.metadata() else {
        return false;
    };
    if meta.len() > 64 {
        return false;
    }
    let mut text = String::new();
    if !(file.read_to_string(&mut text).is_ok() && text.trim() == hash) {
        return false;
    }
    let rel = Path::new(top).join(hash);
    match top {
        crate::cache::RUNTIME => holds_exactly(
            layout,
            &rel,
            FILES.iter().filter(|(rel, _)| shared_file(rel)),
            Match::Size,
        ),
        crate::cache::BUNDLED => holds_exactly(layout, &rel, BUNDLED_FILES.iter(), Match::Contents),
        _ => false,
    }
}

/// How closely a finished tree's files must match their embedded originals
#[derive(Clone, Copy)]
enum Match {
    /// Same length
    Size,
    /// Same bytes
    Contents,
}

/// Whether the real directory `rel` under `layout` holds exactly the embedded `files`, each a
/// regular file matching its embedded original by `match_by`, `.complete`, and the directories
/// between them, with no other entry and no symlink anywhere
fn holds_exactly(
    layout: &Path,
    rel: &Path,
    files: impl Iterator<Item = &'static (&'static str, &'static str)>,
    match_by: Match,
) -> bool {
    use std::collections::BTreeMap;
    if warpspec_cachefile::verify_real_dir_under(layout, rel).is_err() {
        return false;
    }
    let mut expected: BTreeMap<String, &str> = files
        .map(|(rel, contents)| (rel.to_string(), *contents))
        .collect();
    let mut dirs = std::collections::BTreeSet::new();
    for rel in expected.keys() {
        let mut cur = rel.as_str();
        while let Some((parent, _)) = cur.rsplit_once('/') {
            dirs.insert(parent.to_string());
            cur = parent;
        }
    }
    fn walk(
        dir: &Path,
        prefix: &str,
        expected: &mut BTreeMap<String, &str>,
        dirs: &std::collections::BTreeSet<String>,
        match_by: Match,
    ) -> bool {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return false;
        };
        for entry in entries {
            let Ok(entry) = entry else {
                return false;
            };
            let Ok(ft) = entry.file_type() else {
                return false;
            };
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                return false;
            };
            let rel = if prefix.is_empty() {
                name.to_string()
            } else {
                format!("{prefix}/{name}")
            };
            let ok = if ft.is_dir() {
                dirs.contains(&rel) && walk(&entry.path(), &rel, expected, dirs, match_by)
            } else if ft.is_file() && rel == ".complete" {
                true
            } else if ft.is_file() {
                expected.remove(&rel).is_some_and(|contents| {
                    std::fs::symlink_metadata(entry.path())
                        .is_ok_and(|m| m.is_file() && m.len() == contents.len() as u64)
                        && match match_by {
                            Match::Size => true,
                            Match::Contents => {
                                std::fs::read(entry.path()).is_ok_and(|b| b == contents.as_bytes())
                            }
                        }
                })
            } else {
                false
            };
            if !ok {
                return false;
            }
        }
        true
    }
    walk(&layout.join(rel), "", &mut expected, &dirs, match_by) && expected.is_empty()
}

/// Verifies that an incomplete directory at `root` contains only real directories and unmodified
/// regular files belonging to the embedded tree `keep` selects (plus an optional matching
/// `.complete` stamp), with at least one embedded file present and no modified files, foreign
/// files, symlinks or special files, so replacing it can never destroy user edits or data
fn verify_replaceable_incomplete_tree(
    root: &Path,
    hash: &str,
    keep: &impl Fn(&str) -> bool,
) -> Result<()> {
    use std::collections::{BTreeMap, BTreeSet};
    let meta = std::fs::symlink_metadata(root)
        .wrap_err_with(|| format!("read incomplete cache directory {}", root.display()))?;
    if meta.is_symlink() || !meta.is_dir() {
        return Err(eyre!(
            "refusing to replace {}: not a real directory",
            root.display()
        ));
    }
    let mut allowed_files: BTreeMap<&str, &str> = BTreeMap::new();
    let mut allowed_dirs: BTreeSet<String> = BTreeSet::new();
    for (rel, contents) in FILES.iter().filter(|(rel, _)| keep(rel)) {
        allowed_files.insert(*rel, *contents);
        let mut cur = *rel;
        while let Some((parent, _)) = cur.rsplit_once('/') {
            allowed_dirs.insert(parent.to_string());
            cur = parent;
        }
    }
    fn walk(
        root: &Path,
        cur: &Path,
        prefix: &str,
        hash: &str,
        allowed_files: &BTreeMap<&str, &str>,
        allowed_dirs: &BTreeSet<String>,
        saw_embedded: &mut bool,
    ) -> Result<()> {
        let entries = std::fs::read_dir(cur)
            .wrap_err_with(|| format!("read incomplete cache directory {}", cur.display()))?;
        for entry in entries {
            let entry = entry.wrap_err_with(|| format!("read entry in {}", cur.display()))?;
            let ft = entry
                .file_type()
                .wrap_err_with(|| format!("stat {}", entry.path().display()))?;
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                return Err(eyre!(
                    "refusing to replace incomplete cache directory {}: contains non-UTF-8 entry {}",
                    root.display(),
                    entry.path().display()
                ));
            };
            if ft.is_symlink() {
                return Err(eyre!(
                    "refusing to replace incomplete cache directory {}: contains symlink {}",
                    root.display(),
                    entry.path().display()
                ));
            }
            let rel = if prefix.is_empty() {
                name.to_string()
            } else {
                format!("{prefix}/{name}")
            };
            if ft.is_dir() {
                if !allowed_dirs.contains(&rel) {
                    return Err(eyre!(
                        "refusing to replace incomplete cache directory {}: contains unexpected directory {}",
                        root.display(),
                        entry.path().display()
                    ));
                }
                walk(
                    root,
                    &entry.path(),
                    &rel,
                    hash,
                    allowed_files,
                    allowed_dirs,
                    saw_embedded,
                )?;
            } else if ft.is_file() {
                if rel == ".complete" {
                    let meta = std::fs::symlink_metadata(entry.path())
                        .wrap_err_with(|| format!("stat {}", entry.path().display()))?;
                    if !meta.is_file() || meta.len() > 64 {
                        return Err(eyre!(
                            "refusing to replace modified cache directory {}: {} does not match expected stamp",
                            root.display(),
                            entry.path().display()
                        ));
                    }
                    let text = std::fs::read_to_string(entry.path())
                        .wrap_err_with(|| format!("read {}", entry.path().display()))?;
                    if text.trim() != hash {
                        return Err(eyre!(
                            "refusing to replace modified cache directory {}: {} does not match expected stamp",
                            root.display(),
                            entry.path().display()
                        ));
                    }
                    continue;
                }
                let Some(&expected) = allowed_files.get(rel.as_str()) else {
                    return Err(eyre!(
                        "refusing to replace incomplete cache directory {}: contains unexpected file {}",
                        root.display(),
                        entry.path().display()
                    ));
                };
                let meta = std::fs::symlink_metadata(entry.path())
                    .wrap_err_with(|| format!("stat {}", entry.path().display()))?;
                if !meta.is_file() || meta.len() != expected.len() as u64 {
                    return Err(eyre!(
                        "refusing to replace modified cache directory {}: {} does not match embedded contents",
                        root.display(),
                        entry.path().display()
                    ));
                }
                let bytes = std::fs::read(entry.path())
                    .wrap_err_with(|| format!("read {}", entry.path().display()))?;
                if bytes != expected.as_bytes() {
                    return Err(eyre!(
                        "refusing to replace modified cache directory {}: {} does not match embedded contents",
                        root.display(),
                        entry.path().display()
                    ));
                }
                *saw_embedded = true;
            } else {
                return Err(eyre!(
                    "refusing to replace incomplete cache directory {}: contains special entry {}",
                    root.display(),
                    entry.path().display()
                ));
            }
        }
        Ok(())
    }
    let mut saw_embedded = false;
    walk(
        root,
        root,
        "",
        hash,
        &allowed_files,
        &allowed_dirs,
        &mut saw_embedded,
    )?;
    if !saw_embedded {
        return Err(eyre!(
            "refusing to replace foreign or empty cache directory {}: missing embedded files",
            root.display()
        ));
    }
    Ok(())
}

/// The points in `install` where a test publishes a tree the way a binary from before the
/// runtime lock could, without taking it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    Staged,
    MovedAside,
}

/// How many times `install` replaces an incomplete tree before giving up on a cache that
/// another process keeps rewriting
const INSTALL_ATTEMPTS: usize = 4;

/// Installs the embedded files `keep` picks at `<cache.root>/<top>/<hash>/` unless a complete one
/// is there. A binary from before the runtime lock may publish a complete tree at any point
/// without it; one for the same hash holds the same files, so a complete tree found there is kept
/// rather than moved aside or treated as a failed install. An incomplete directory that holds any
/// foreign file or symlink is refused and preserved untouched
fn install(
    cache: &Cache,
    top: &str,
    hash: &str,
    keep: impl Fn(&str) -> bool,
    mut at: impl FnMut(Step),
) -> Result<()> {
    if is_complete(&cache.root, top, hash) {
        return Ok(());
    }

    let root = cache.root.join(top).join(hash);
    // the tree is staged in a subdirectory, as the scratch directory itself carries its stamp
    let stage = cache.scratch("runtime")?;
    let tree = stage.path().join("tree");
    write_files(&tree, &keep)?;
    std::fs::write(tree.join(".complete"), hash)?;
    warpspec_cachefile::ensure_real_dir_under(&cache.root, Path::new(top))
        .wrap_err_with(|| format!("create {}", cache.root.join(top).display()))?;
    at(Step::Staged);

    for _ in 0..INSTALL_ATTEMPTS {
        if is_complete(&cache.root, top, hash) {
            return Ok(());
        }
        // never let POSIX `rename` silently overwrite a pre-existing empty foreign directory
        if root.symlink_metadata().is_err() {
            match std::fs::rename(&tree, &root) {
                Ok(()) => return Ok(()),
                Err(err) => {
                    if root.symlink_metadata().is_err() {
                        return Err(err).wrap_err_with(|| {
                            format!("could not write the runtime sources to {}", root.display())
                        });
                    }
                }
            }
            if is_complete(&cache.root, top, hash) {
                return Ok(());
            }
        }

        // only replace an incomplete tree that contains exclusively unmodified embedded
        // files; never delete a directory that holds edited files, foreign files or symlinks
        verify_replaceable_incomplete_tree(&root, hash, &keep)?;
        let stale = cache.scratch("runtime-stale")?;
        match std::fs::rename(&root, stale.path().join("tree")) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(e).wrap_err_with(|| {
                    format!(
                        "move incomplete runtime sources aside from {}",
                        root.display()
                    )
                });
            }
        }
        at(Step::MovedAside);
    }

    if is_complete(&cache.root, top, hash) {
        return Ok(());
    }
    Err(eyre!(
        "could not write the runtime sources to {}: another process kept replacing them",
        root.display()
    ))
}

/// Writes every embedded file under `dir`
pub fn write_into(dir: &Path) -> Result<Tree> {
    write_files(dir, |_| true)
}

/// Writes the embedded files `keep` picks under `dir`
fn write_files(dir: &Path, keep: impl Fn(&str) -> bool) -> Result<Tree> {
    embedded().map_err(|e| eyre!(e))?;
    for (rel, contents) in FILES.iter().filter(|(rel, _)| keep(rel)) {
        let path = dir.join(rel);
        std::fs::create_dir_all(path.parent().expect("a file has a parent"))
            .wrap_err_with(|| format!("create {}", path.display()))?;
        std::fs::write(&path, contents).wrap_err_with(|| format!("write {}", path.display()))?;
    }

    Ok(Tree {
        root: dir.to_path_buf(),
    })
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::sync::mpsc;
    use std::time::Duration;

    use super::{
        BUNDLED_FILES, FILES, Step, bundled, bundled_file, hash, install, is_complete, shared,
        shared_file, write_files,
    };
    use crate::cache::Cache;

    #[test]
    fn the_bundled_run_is_exactly_the_bundled_files() {
        let filtered: Vec<_> = FILES.iter().filter(|(rel, _)| bundled_file(rel)).collect();
        let run: Vec<_> = BUNDLED_FILES.iter().collect();
        assert!(!run.is_empty());
        assert!(run.iter().any(|(rel, _)| *rel == "gen/modules/Bags.tla"));
        assert_eq!(run, filtered);
    }

    fn cache(dir: &Path) -> Cache {
        Cache::for_test(dir.to_path_buf())
    }

    /// A tree missing `.complete` and most embedded files, as a CI cache's cleanup leaves it,
    /// while the remaining file still holds its unmodified embedded bytes
    fn prune(root: &Path) {
        let cargo_toml = FILES
            .iter()
            .find_map(|(rel, contents)| (*rel == "host/Cargo.toml").then_some(*contents))
            .expect("host/Cargo.toml is embedded");
        std::fs::create_dir_all(root.join("host")).expect("a pruned tree");
        std::fs::write(root.join("host/Cargo.toml"), cargo_toml).expect("a pruned manifest");
    }

    /// Publishes a complete tree at `root` the way a binary from before the runtime lock
    /// does, its `.complete` ending in a newline, which `install` never writes, so a test can
    /// tell that binary's tree apart ([`published_unlocked`])
    fn publish_unlocked(cache: &Cache, root: &Path) {
        let tmp = cache.scratch("unlocked").expect("a scratch directory");
        let tree = tmp.path().join("tree");
        write_files(&tree, shared_file).expect("the tree");
        std::fs::write(tree.join(".complete"), format!("{}\n", hash())).expect("the marker");
        std::fs::rename(&tree, root).expect("publish");
    }

    /// Whether the tree at `root` is the one [`publish_unlocked`] published
    fn published_unlocked(root: &Path) -> bool {
        std::fs::read_to_string(root.join(".complete")).ok() == Some(format!("{}\n", hash()))
    }

    fn scratch_entries(cache: &Cache) -> Vec<PathBuf> {
        std::fs::read_dir(cache.root.join("tmp"))
            .map(|d| d.map(|e| e.expect("an entry").path()).collect())
            .unwrap_or_default()
    }

    #[test]
    fn a_tree_published_after_the_pruned_one_moves_aside_is_kept() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let root = cache.runtime_dir(hash());
        prune(&root);

        let mut steps = Vec::new();
        install(&cache, crate::cache::RUNTIME, hash(), shared_file, |step| {
            steps.push(step);
            if step == Step::MovedAside {
                publish_unlocked(&cache, &root);
            }
        })
        .expect("install accepts the published tree");

        assert_eq!(steps, [Step::Staged, Step::MovedAside]);
        assert!(is_complete(&cache.root, crate::cache::RUNTIME, hash()));
        assert!(published_unlocked(&root), "the published tree was replaced");
        assert!(root.join("host/Cargo.toml").is_file());
        assert_eq!(scratch_entries(&cache), Vec::<PathBuf>::new());
    }

    #[test]
    fn a_tree_published_while_staging_is_never_moved_aside() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let root = cache.runtime_dir(hash());
        prune(&root);

        let mut steps = Vec::new();
        install(&cache, crate::cache::RUNTIME, hash(), shared_file, |step| {
            steps.push(step);
            if step == Step::Staged {
                std::fs::remove_dir_all(&root).expect("the pruned tree");
                publish_unlocked(&cache, &root);
            }
        })
        .expect("install accepts the published tree");

        assert_eq!(steps, [Step::Staged]);
        assert!(published_unlocked(&root), "the published tree moved aside");
        assert_eq!(scratch_entries(&cache), Vec::<PathBuf>::new());
    }

    #[test]
    fn a_pruned_tree_is_replaced() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let root = cache.runtime_dir(hash());
        prune(&root);

        let tree = shared(&cache).expect("the shared tree");
        assert_eq!(tree.root, root);
        assert!(is_complete(&cache.root, crate::cache::RUNTIME, hash()));
        assert!(root.join(".complete").is_file());
        let manifest = std::fs::read_to_string(root.join("host/Cargo.toml")).unwrap();
        assert!(manifest.contains("tla-gpu-host"));
        assert!(root.join("host/src/lib.rs").is_file());
        assert_eq!(scratch_entries(&cache), Vec::<PathBuf>::new());
    }

    #[test]
    fn incomplete_bundled_or_runtime_with_foreign_file_is_refused_and_preserved() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let b = bundled(&cache).expect("initial bundled install");
        let notes = b.root.join("notes.txt");
        std::fs::remove_file(b.root.join(".complete")).unwrap();
        std::fs::write(&notes, "review fixture notes\n").unwrap();

        let err = bundled(&cache).expect_err("must refuse incomplete bundled dir with notes.txt");
        assert!(
            err.to_string().contains("unexpected file"),
            "unexpected error: {err:#}"
        );
        assert_eq!(
            std::fs::read_to_string(&notes).unwrap(),
            "review fixture notes\n"
        );

        let r = cache.runtime_dir(hash());
        prune(&r);
        let r_notes = r.join("notes.txt");
        std::fs::write(&r_notes, "keep runtime notes\n").unwrap();
        let err = shared(&cache).expect_err("must refuse incomplete runtime dir with notes.txt");
        assert!(
            err.to_string().contains("unexpected file"),
            "unexpected error: {err:#}"
        );
        assert_eq!(
            std::fs::read_to_string(&r_notes).unwrap(),
            "keep runtime notes\n"
        );
    }

    /// A finished tree is trusted only as exactly the embedded files: a module planted in it,
    /// as a file or a symlink, or an embedded file edited in place, makes it unfinished and
    /// refused with the user's file preserved untouched; an empty pre-existing directory is
    /// likewise refused
    #[test]
    fn a_finished_tree_holding_anything_else_or_edited_is_refused() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = cache(dir.path());
        let b = bundled(&cache).expect("the bundled tree");
        assert!(is_complete(&cache.root, crate::cache::BUNDLED, hash()));

        let planted = b.modules_dir().join("Planted.tla");
        std::fs::write(&planted, "---- MODULE Planted ----\n====\n").unwrap();
        assert!(!is_complete(&cache.root, crate::cache::BUNDLED, hash()));
        let err = bundled(&cache).expect_err("a planted module is refused");
        assert!(err.to_string().contains("unexpected file"), "{err:#}");
        assert!(planted.is_file());
        std::fs::remove_file(&planted).unwrap();

        #[cfg(unix)]
        {
            let outside = dir.path().join("Outside.tla");
            std::fs::write(&outside, "---- MODULE Outside ----\n====\n").unwrap();
            std::os::unix::fs::symlink(&outside, &planted).unwrap();
            assert!(!is_complete(&cache.root, crate::cache::BUNDLED, hash()));
            let err = bundled(&cache).expect_err("a planted link is refused");
            assert!(err.to_string().contains("symlink"), "{err:#}");
            assert!(std::fs::symlink_metadata(&planted).is_ok());
            std::fs::remove_file(&planted).unwrap();
        }

        let bags = b.modules_dir().join("Bags.tla");
        let edited = "---- MODULE Bags ----\n\\* user edit\n====\n";
        std::fs::write(&bags, edited).unwrap();
        assert!(!is_complete(&cache.root, crate::cache::BUNDLED, hash()));
        let err = bundled(&cache).expect_err("an edited bundled module must be refused");
        assert!(
            err.to_string().contains("does not match embedded contents"),
            "{err:#}"
        );
        assert_eq!(std::fs::read_to_string(&bags).unwrap(), edited);

        // an empty pre-existing directory at bundled/<hash> is also refused, never overwritten
        let dir2 = tempfile::tempdir().expect("a temporary directory");
        let cache2 = Cache::for_test(dir2.path().to_path_buf());
        let empty = cache2.bundled_dir(hash());
        std::fs::create_dir_all(&empty).unwrap();
        let err = bundled(&cache2).expect_err("empty pre-existing bundled dir must be refused");
        assert!(
            err.to_string().contains("missing embedded files"),
            "{err:#}"
        );
        assert!(std::fs::read_dir(&empty).unwrap().next().is_none());
    }

    #[test]
    fn threads_repairing_one_cache_and_two_caches_all_succeed() {
        let one = tempfile::tempdir().expect("a temporary directory");
        let two = tempfile::tempdir().expect("a temporary directory");
        let caches = [cache(one.path()), cache(two.path())];
        for cache in &caches {
            prune(&cache.runtime_dir(hash()));
        }

        let barrier = std::sync::Barrier::new(8);
        std::thread::scope(|s| {
            for i in 0..8 {
                let cache = &caches[i % 2];
                let barrier = &barrier;
                s.spawn(move || {
                    barrier.wait();
                    let tree = shared(cache).expect("the shared tree");
                    assert!(tree.host_dir().join("Cargo.toml").is_file());
                });
            }
        });
        for cache in &caches {
            let root = cache.runtime_dir(hash());
            assert!(is_complete(&cache.root, crate::cache::RUNTIME, hash()));
            assert!(root.join(".complete").is_file());
            assert!(root.join("host/src/lib.rs").is_file());
        }
    }

    #[test]
    fn the_runtime_lock_excludes_threads_of_one_process_per_cache() {
        let one = tempfile::tempdir().expect("a temporary directory");
        let two = tempfile::tempdir().expect("a temporary directory");
        let held = cache(one.path()).runtime_lock(hash()).expect("the lock");

        let (other_tx, other_rx) = mpsc::channel();
        let (same_tx, same_rx) = mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                let _lock = cache(two.path()).runtime_lock(hash()).expect("the lock");
                other_tx.send(()).expect("send");
            });
            s.spawn(|| {
                let _lock = cache(one.path()).runtime_lock(hash()).expect("the lock");
                same_tx.send(()).expect("send");
            });

            other_rx
                .recv_timeout(Duration::from_secs(10))
                .expect("an independent cache's lock never waits");
            assert!(
                same_rx.recv_timeout(Duration::from_millis(300)).is_err(),
                "a second open of a held lock went through"
            );
            drop(held);
            same_rx
                .recv_timeout(Duration::from_secs(10))
                .expect("the lock is taken once released");
        });
    }

    /// build.rs names the runtime as hashing the embedded files here would
    #[test]
    fn the_build_time_hash_is_the_files_hash() {
        let full =
            crate::cache::hash_parts(FILES.iter().flat_map(|(p, c)| [p.as_bytes(), c.as_bytes()]));
        assert_eq!(hash(), &full[..16]);
    }

    /// A check that runs no rustc build writes the bundled modules alone
    #[test]
    fn the_bundled_tree_holds_only_the_generator_modules() {
        let dir = tempfile::tempdir().unwrap();
        let cache = Cache::for_test(dir.path().to_path_buf());
        let b = bundled(&cache).unwrap();
        assert!(b.modules_dir().join("Bags.tla").is_file());
        assert!(!b.root.join("host").exists());
        assert!(!cache.runtime_dir(hash()).exists());
        let s = shared(&cache).unwrap();
        assert!(s.host_dir().join("Cargo.toml").is_file());
        assert!(!s.root.join("kernels").exists());
    }
}
