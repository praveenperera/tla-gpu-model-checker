//! Per-model locks, `models/<key>.lock`, beside the directory each one guards
//!
//! A check takes its model's lock shared before `models/<key>/` exists and holds it until the
//! process exits, so no other process can evict a model while it is being written or used.
//! Eviction takes the lock exclusively without waiting and holds it through the directory's
//! removal, then (on Unix) unlinks the lock file while still holding it. A holder that opened
//! the file before the unlink sees that the path no longer names its file and opens the new
//! one, so a lock on an unlinked file never stands in for the live one

use std::fs::File;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use crate::cache::{LOCK_SUFFIX, MODELS};

/// How many times a shared acquire reopens the lock file that eviction unlinked under it before
/// giving up; each retry means one whole eviction of the same key, so a few are plenty
const ATTEMPTS: usize = 64;

/// `models/<key>.lock` for the model directory `models/<key>`
pub fn path_for(model_dir: &Path) -> PathBuf {
    let mut name = model_dir.file_name().unwrap_or_default().to_os_string();
    name.push(LOCK_SUFFIX);
    model_dir.with_file_name(name)
}

/// The model key a lock file named `name` guards, if `name` is `<key>.lock` for a model key
pub fn key_of(name: &str) -> Option<&str> {
    name.strip_suffix(LOCK_SUFFIX)
        .filter(|k| crate::cache::is_model_key(k))
}

/// Takes `model_dir`'s lock shared, waiting for any eviction of it to finish, so the directory
/// can be created, written and read until the returned file drops
pub fn acquire_shared(model_dir: &Path) -> io::Result<File> {
    let path = path_for(model_dir);
    if let Some(parent) = path.parent() {
        match std::fs::symlink_metadata(parent) {
            Ok(m) if !m.is_dir() => {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    format!("{} is not a directory", parent.display()),
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => {
                std::fs::create_dir_all(parent)?;
            }
            Err(e) => return Err(e),
        }
    }
    for _ in 0..ATTEMPTS {
        let file = open(&path)?;
        file.lock_shared()?;
        if is_current(&file, &path) {
            return Ok(file);
        }
    }
    Err(io::Error::other(format!(
        "{} kept being replaced while it was locked",
        path.display()
    )))
}

/// An exclusive hold on a model's lock, which eviction keeps through the removal of the model
/// directory
#[derive(Debug)]
pub struct Exclusive {
    /// The lock file, which only Unix unlinks
    #[cfg(unix)]
    path: PathBuf,
    _file: File,
}

impl Exclusive {
    /// Takes `model_dir`'s lock exclusively without waiting: None while any check holds it, or
    /// when the models directory or lock path is a symlink or non-regular file
    pub fn try_acquire(model_dir: &Path) -> Option<Self> {
        let path = path_for(model_dir);
        if !path.parent().is_some_and(is_real_dir) {
            return None;
        }
        let file = open(&path).ok()?;
        file.try_lock().ok()?;
        is_current(&file, &path).then_some(Self {
            #[cfg(unix)]
            path,
            _file: file,
        })
    }

    /// Unlinks the lock file while still holding it (on Unix), once its model directory is
    /// gone, so evicted models leave no lock files behind; a waiting holder then reopens a
    /// fresh one
    pub fn release_removed(self) {
        // off Unix an open file's identity cannot be checked against its path, so a holder
        // could keep a lock on an unlinked file; there the empty lock file stays instead
        #[cfg(unix)]
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Removes lock files under `models/` whose model directory is gone and that no check holds.
/// Never follows a symlink standing in for `models/` or for a lock entry
pub fn sweep_orphans(root: &Path) {
    let dir = root.join(MODELS);
    if !is_real_dir(&dir) {
        return;
    }
    let Ok(entries) = std::fs::read_dir(&dir) else {
        return;
    };
    for entry in entries.flatten() {
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_symlink() || !ft.is_file() {
            continue;
        }
        let name = entry.file_name();
        let Some(key) = name.to_str().and_then(key_of) else {
            continue;
        };
        let model_dir = dir.join(key);
        if std::fs::symlink_metadata(&model_dir).is_ok() {
            continue;
        }
        if let Some(lock) = Exclusive::try_acquire(&model_dir) {
            // a check may have created the directory between the look above and the lock
            if is_real_dir(&dir) && std::fs::symlink_metadata(&model_dir).is_err() {
                lock.release_removed();
            }
        }
    }
}

/// Whether `path` is a real directory, never following a symlink
fn is_real_dir(path: &Path) -> bool {
    std::fs::symlink_metadata(path).is_ok_and(|m| m.is_dir())
}

/// Opens the lock file at `path`, creating it, refusing anything but a regular file so a
/// symlink planted there is never followed or locked in its place
fn open(path: &Path) -> io::Result<File> {
    match std::fs::symlink_metadata(path) {
        Ok(m) if !m.is_file() => {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a regular file", path.display()),
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(path)
}

/// Whether `path` still names the open `file`, which eviction's unlink can make false
#[cfg(unix)]
fn is_current(file: &File, path: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    match (file.metadata(), std::fs::symlink_metadata(path)) {
        (Ok(a), Ok(b)) => b.is_file() && a.dev() == b.dev() && a.ino() == b.ino(),
        _ => false,
    }
}

/// Off Unix eviction never unlinks a lock file, so the open file is the one at `path`
#[cfg(not(unix))]
fn is_current(_file: &File, path: &Path) -> bool {
    std::fs::symlink_metadata(path).is_ok_and(|m| m.is_file())
}

#[cfg(test)]
mod tests {
    use super::{Exclusive, acquire_shared, path_for, sweep_orphans};

    const KEY: &str = "0123456789abcdef0123";

    #[test]
    fn a_shared_hold_blocks_eviction_before_the_model_directory_exists() {
        let t = tempfile::tempdir().unwrap();
        let model_dir = t.path().join("models").join(KEY);
        let held = acquire_shared(&model_dir).expect("shared lock");
        assert!(!model_dir.exists(), "the lock comes before the directory");
        assert!(Exclusive::try_acquire(&model_dir).is_none());
        // an orphan sweep never takes a held lock
        sweep_orphans(t.path());
        assert!(path_for(&model_dir).is_file());
        drop(held);
        let ex = Exclusive::try_acquire(&model_dir).expect("free once released");
        ex.release_removed();
        #[cfg(unix)]
        assert!(!path_for(&model_dir).exists());
    }

    #[cfg(unix)]
    #[test]
    fn a_holder_of_an_unlinked_lock_reopens_the_live_one() {
        let t = tempfile::tempdir().unwrap();
        let model_dir = t.path().join("models").join(KEY);
        std::fs::create_dir_all(&model_dir).unwrap();
        let ex = Exclusive::try_acquire(&model_dir).expect("exclusive");
        let waiter = std::thread::spawn({
            let model_dir = model_dir.clone();
            move || acquire_shared(&model_dir).expect("shared after eviction")
        });
        std::thread::sleep(std::time::Duration::from_millis(50));
        ex.release_removed();
        let held = waiter.join().unwrap();
        // the waiter holds the file now at the path, so eviction cannot take it
        assert!(path_for(&model_dir).is_file());
        assert!(Exclusive::try_acquire(&model_dir).is_none());
        drop(held);
    }

    #[cfg(unix)]
    #[test]
    fn a_symlink_at_the_lock_path_is_refused() {
        let t = tempfile::tempdir().unwrap();
        let model_dir = t.path().join("models").join(KEY);
        std::fs::create_dir_all(model_dir.parent().unwrap()).unwrap();
        let target = t.path().join("elsewhere");
        std::fs::write(&target, "x").unwrap();
        std::os::unix::fs::symlink(&target, path_for(&model_dir)).unwrap();
        assert!(acquire_shared(&model_dir).is_err());
        assert!(Exclusive::try_acquire(&model_dir).is_none());
        assert_eq!(std::fs::read_to_string(&target).unwrap(), "x");
    }

    #[cfg(unix)]
    #[test]
    fn a_symlink_at_models_dir_is_never_followed_by_sweep_or_locks() {
        let t = tempfile::tempdir().unwrap();
        let root = t.path().join("cache");
        std::fs::create_dir_all(&root).unwrap();
        let outside = t.path().join("outside");
        std::fs::create_dir_all(&outside).unwrap();
        let witness = outside.join(format!("{KEY}.lock"));
        std::fs::write(&witness, "outside lock\n").unwrap();
        std::os::unix::fs::symlink(&outside, root.join("models")).unwrap();

        sweep_orphans(&root);
        assert_eq!(std::fs::read_to_string(&witness).unwrap(), "outside lock\n");
        let model_dir = root.join("models").join(KEY);
        assert!(acquire_shared(&model_dir).is_err());
        assert!(Exclusive::try_acquire(&model_dir).is_none());
        assert_eq!(std::fs::read_to_string(&witness).unwrap(), "outside lock\n");
    }
}
