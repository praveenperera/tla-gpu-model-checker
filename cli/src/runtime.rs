//! The host driver, shared model and kernel sources embedded at build time (build.rs),
//! written out under the cache so `warpspec` needs no repository checkout to compile a runner

use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

use color_eyre::eyre::{Result, WrapErr};

use crate::cache::{self, Cache};

include!(concat!(env!("OUT_DIR"), "/runtime_files.rs"));

/// Hash of every embedded file and its path: the runtime tree's directory name, and part of
/// every model's cache key, so a changed driver never reuses a runner built from the old one
pub fn hash() -> &'static str {
    static HASH: OnceLock<String> = OnceLock::new();
    HASH.get_or_init(|| {
        let full = cache::hash_parts(FILES.iter().flat_map(|(p, c)| [p.as_bytes(), c.as_bytes()]));
        full[..16].to_string()
    })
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

    /// The generator's bundled modules (TLC's Bags), passed as the last `--lib` so an
    /// installed generator finds them without its source directory
    pub fn modules_dir(&self) -> PathBuf {
        self.root.join("gen/modules")
    }
}

/// Whether the shared tree holds the embedded file `rel`
fn shared_file(rel: &str) -> bool {
    !rel.starts_with("kernels/")
}

/// The shared tree under `runtime/<hash>/`, written once
pub fn shared(cache: &Cache) -> Result<SharedTree> {
    let hash = hash();
    let root = cache.runtime_dir(hash);
    if root.join(".complete").is_file() {
        return Ok(SharedTree { root });
    }

    // serialize concurrent repairs of one runtime hash so a process that saw a pruned tree
    // before another finished installing it never moves the new tree aside
    static LOCK: Mutex<()> = Mutex::new(());
    let _in_process = LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _lock = cache.runtime_lock(hash)?;

    if root.join(".complete").is_file() {
        return Ok(SharedTree { root });
    }

    let tmp = cache.scratch("runtime")?;
    write_files(tmp.path(), shared_file)?;
    std::fs::write(tmp.path().join(".complete"), hash)?;
    std::fs::create_dir_all(root.parent().expect("runtime/<hash> has a parent"))?;
    if root.symlink_metadata().is_ok() {
        // a finished tree only ever arrives whole by rename, so one without its marker never
        // finished or was pruned since, as a CI cache's cleanup of target/ prunes it, and it
        // moves aside under the lock rather than blocking every later check
        let stale = cache.scratch("runtime-stale")?;
        std::fs::rename(&root, stale.path().join("tree")).wrap_err_with(|| {
            format!(
                "move incomplete runtime sources aside from {}",
                root.display()
            )
        })?;
    }
    std::fs::rename(tmp.path(), &root)
        .wrap_err_with(|| format!("could not write the runtime sources to {}", root.display()))?;

    Ok(SharedTree { root })
}

/// Writes every embedded file under `dir`
pub fn write_into(dir: &Path) -> Result<Tree> {
    write_files(dir, |_| true)
}

/// Writes the embedded files `keep` picks under `dir`
fn write_files(dir: &Path, keep: impl Fn(&str) -> bool) -> Result<Tree> {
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
