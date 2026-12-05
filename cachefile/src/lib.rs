//! Opens, creates and removes files and directories a warpspec cache owns, and refreshes their
//! least recently used order, without ever following a symlink out of the cache
//!
//! Eviction, `cache prune` and `cache clean` own only regular files and real directories, and
//! leave a symlink alone as a foreign entry. Every cache hit and write holds to the same rule,
//! anchored at the cache root: each path component below the root is traversed without following
//! symlinks or reparse points, and a warm hit reads and refreshes the modification time through
//! the one regular-file handle it opened, so a symlink planted anywhere under the cache root
//! (at the leaf, at its parent, or at an intermediate area directory such as `models/`) never
//! lets warpspec read, touch, write or remove a file outside the cache

use std::ffi::OsStr;
use std::fs::File;
use std::io::{self, ErrorKind};
use std::path::{Component, Path, PathBuf};
use std::time::{Duration, SystemTime};

/// How old a cache file's modification time may grow before a warm hit refreshes it
pub const TOUCH_AFTER: Duration = Duration::from_secs(3600);

/// A directory anchored beneath a cache root (`root` + relative path `rel`)
///
/// Operations on a `CacheDir` traverse every component of `rel` beneath `root` without following
/// symlinks or reparse points, so a symlink standing in for any intermediate directory (such as
/// `<cache>/models` or `<cache>/ptx`) is refused rather than followed
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheDir {
    root: PathBuf,
    rel: PathBuf,
}

impl CacheDir {
    /// Anchors operations directly at `root` (empty relative path)
    pub fn root(root: impl Into<PathBuf>) -> Self {
        Self {
            root: root.into(),
            rel: PathBuf::new(),
        }
    }

    /// Anchors operations at `rel` beneath the cache `root`
    pub fn under(root: impl Into<PathBuf>, rel: impl Into<PathBuf>) -> Self {
        Self {
            root: root.into(),
            rel: rel.into(),
        }
    }

    /// The cache root this directory is anchored under
    pub fn cache_root(&self) -> &Path {
        &self.root
    }

    /// The relative path beneath [`Self::cache_root`]
    pub fn rel(&self) -> &Path {
        &self.rel
    }

    /// The joined filesystem path for reporting or passing to OS APIs after verification
    pub fn path(&self) -> PathBuf {
        if self.rel.as_os_str().is_empty() {
            self.root.clone()
        } else {
            self.root.join(&self.rel)
        }
    }

    /// Opens the regular file `name` inside this directory without following any symlink below
    /// [`Self::cache_root`]
    pub fn open_regular(&self, name: impl AsRef<Path>) -> io::Result<File> {
        let joined = self.join_rel(name.as_ref());
        open_regular_under(&self.root, &joined)
    }

    /// Removes the regular file `name` inside this directory without following any symlink below
    /// [`Self::cache_root`]
    pub fn remove_regular(&self, name: impl AsRef<Path>) -> io::Result<()> {
        let joined = self.join_rel(name.as_ref());
        remove_regular_under(&self.root, &joined)
    }

    /// Verifies that every component from [`Self::cache_root`] to this directory exists as a real
    /// directory (never a symlink or reparse point)
    pub fn verify_dir(&self) -> io::Result<()> {
        verify_real_dir_under(&self.root, &self.rel)
    }

    /// Creates [`Self::cache_root`] and each missing component of [`Self::rel`] as real
    /// directories, refusing any symlink or non-directory component beneath the root
    pub fn ensure_dir(&self) -> io::Result<()> {
        ensure_real_dir_under(&self.root, &self.rel)
    }

    fn join_rel(&self, name: &Path) -> PathBuf {
        if self.rel.as_os_str().is_empty() {
            name.to_path_buf()
        } else {
            self.rel.join(name)
        }
    }
}

/// Opens the regular file at `rel` beneath `root` for reading, refusing any symlink, reparse
/// point, parent-traversal component (`..`), or non-regular file (FIFO, socket, device or
/// directory) at any component beneath `root`
///
/// The file is opened with the right to set its times, where the platform asks for one, so
/// [`touch_if_stale`] can refresh it through the returned handle
pub fn open_regular_under(root: &Path, rel: &Path) -> io::Result<File> {
    let comps = normal_components(rel, false)?;
    platform::open_regular_under(root, &comps)
}

/// Opens an existing lock file at `rel` beneath `root` with read/write access for non-blocking
/// lock probing without creating it and without following any symlink beneath `root`; returns
/// `Ok(None)` when `root` or any component of `rel` does not exist
pub fn open_existing_lock_under(root: &Path, rel: &Path) -> io::Result<Option<File>> {
    let comps = normal_components(rel, false)?;
    platform::open_existing_lock_under(root, &comps)
}

/// Removes the regular file at `rel` beneath `root` without following any symlink or reparse
/// point at any component beneath `root`, refusing directories, symlinks and special files
pub fn remove_regular_under(root: &Path, rel: &Path) -> io::Result<()> {
    let comps = normal_components(rel, false)?;
    platform::remove_regular_under(root, &comps)
}

/// Verifies that `root` exists as a directory and every component of `rel` beneath it exists as
/// a real directory (not a symlink or reparse point)
pub fn verify_real_dir_under(root: &Path, rel: &Path) -> io::Result<()> {
    let comps = normal_components(rel, true)?;
    platform::verify_real_dir_under(root, &comps)
}

/// Creates `root` if missing and creates each missing component of `rel` beneath it as a real
/// directory, refusing any existing symlink, reparse point or non-directory beneath `root`
pub fn ensure_real_dir_under(root: &Path, rel: &Path) -> io::Result<()> {
    let comps = normal_components(rel, true)?;
    platform::ensure_real_dir_under(root, &comps)
}

/// Refreshes the modification time of the open `file` when it is older than [`TOUCH_AFTER`],
/// keeping the least recently used order without a write on every warm hit. Ordering only, so
/// a file that cannot be touched fails nothing
pub fn touch_if_stale(file: &File) {
    let stale = file
        .metadata()
        .and_then(|m| m.modified())
        .ok()
        .and_then(|m| SystemTime::now().duration_since(m).ok())
        .is_some_and(|age| age > TOUCH_AFTER);
    if stale {
        let _ = file.set_modified(SystemTime::now());
    }
}

/// Extracts only plain `Component::Normal` segments from `rel`, rejecting absolute paths, `.`,
/// `..` and prefixes so traversal can never escape `root`
fn normal_components(rel: &Path, allow_empty: bool) -> io::Result<Vec<&OsStr>> {
    let mut out = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(name) => out.push(name),
            _ => {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    format!(
                        "{} must be a relative path with plain components only",
                        rel.display()
                    ),
                ));
            }
        }
    }
    if !allow_empty && out.is_empty() {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            "cache file relative path must not be empty",
        ));
    }
    Ok(out)
}

#[cfg(unix)]
mod platform {
    use std::ffi::{CString, OsStr};
    use std::fs::File;
    use std::io::{self, ErrorKind};
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    use std::path::Path;

    fn to_cstring(s: &OsStr) -> io::Result<CString> {
        CString::new(s.as_encoded_bytes()).map_err(|_| {
            io::Error::new(
                ErrorKind::InvalidInput,
                "cache path component contains a NUL byte",
            )
        })
    }

    fn open_root_dir(root: &Path) -> io::Result<OwnedFd> {
        let c = to_cstring(root.as_os_str())?;
        let fd = unsafe {
            libc::open(
                c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(unsafe { OwnedFd::from_raw_fd(fd) })
    }

    fn open_dir_component(parent: &OwnedFd, name: &OsStr) -> io::Result<OwnedFd> {
        let c = to_cstring(name)?;
        let fd = unsafe {
            libc::openat(
                parent.as_raw_fd(),
                c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(unsafe { OwnedFd::from_raw_fd(fd) })
    }

    fn walk_parents(root: &Path, parents: &[&OsStr]) -> io::Result<OwnedFd> {
        let mut dir = open_root_dir(root)?;
        for comp in parents {
            dir = open_dir_component(&dir, comp)?;
        }
        Ok(dir)
    }

    pub(super) fn open_regular_under(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = walk_parents(root, parents)?;
        let c = to_cstring(leaf)?;
        let fd = unsafe {
            libc::openat(
                dir.as_raw_fd(),
                c.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let file = File::from(unsafe { OwnedFd::from_raw_fd(fd) });
        if !file.metadata()?.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "cache entry is not a regular file",
            ));
        }
        Ok(file)
    }

    pub(super) fn open_existing_lock_under(
        root: &Path,
        comps: &[&OsStr],
    ) -> io::Result<Option<File>> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = match walk_parents(root, parents) {
            Ok(d) => d,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        let c = to_cstring(leaf)?;
        let fd = unsafe {
            libc::openat(
                dir.as_raw_fd(),
                c.as_ptr(),
                libc::O_RDWR | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            let err = io::Error::last_os_error();
            if err.kind() == ErrorKind::NotFound {
                return Ok(None);
            }
            return Err(err);
        }
        let file = File::from(unsafe { OwnedFd::from_raw_fd(fd) });
        if !file.metadata()?.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "cache lock is not a regular file",
            ));
        }
        Ok(Some(file))
    }

    pub(super) fn remove_regular_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = walk_parents(root, parents)?;
        let c = to_cstring(leaf)?;
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        let rc = unsafe {
            libc::fstatat(
                dir.as_raw_fd(),
                c.as_ptr(),
                &mut st,
                libc::AT_SYMLINK_NOFOLLOW,
            )
        };
        if rc < 0 {
            return Err(io::Error::last_os_error());
        }
        if (st.st_mode & libc::S_IFMT) != libc::S_IFREG {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "refusing to remove non-regular cache entry",
            ));
        }
        let rc = unsafe { libc::unlinkat(dir.as_raw_fd(), c.as_ptr(), 0) };
        if rc < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn verify_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let _dir = walk_parents(root, comps)?;
        Ok(())
    }

    pub(super) fn ensure_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        std::fs::create_dir_all(root)?;
        let mut dir = open_root_dir(root)?;
        for comp in comps {
            dir = match open_dir_component(&dir, comp) {
                Ok(next) => next,
                Err(e) if e.kind() == ErrorKind::NotFound => {
                    let c = to_cstring(comp)?;
                    let rc = unsafe { libc::mkdirat(dir.as_raw_fd(), c.as_ptr(), 0o777) };
                    if rc < 0 {
                        let err = io::Error::last_os_error();
                        if err.kind() != ErrorKind::AlreadyExists {
                            return Err(err);
                        }
                    }
                    open_dir_component(&dir, comp)?
                }
                Err(e) => return Err(e),
            };
        }
        Ok(())
    }
}

#[cfg(windows)]
mod platform {
    use std::ffi::OsStr;
    use std::fs::File;
    use std::io::{self, ErrorKind};
    use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
    use std::path::{Path, PathBuf};

    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
    const GENERIC_READ: u32 = 0x8000_0000;
    const GENERIC_WRITE: u32 = 0x4000_0000;
    const FILE_WRITE_ATTRIBUTES: u32 = 0x0100;
    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

    fn is_reparse(meta: &std::fs::Metadata) -> bool {
        meta.is_symlink() || (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
    }

    fn check_real_dir(path: &Path) -> io::Result<()> {
        let meta = std::fs::symlink_metadata(path)?;
        if is_reparse(&meta) || !meta.is_dir() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a real directory", path.display()),
            ));
        }
        Ok(())
    }

    fn verify_chain(root: &Path, dirs: &[&OsStr]) -> io::Result<PathBuf> {
        let root_meta = std::fs::metadata(root)?;
        if !root_meta.is_dir() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a directory", root.display()),
            ));
        }
        let mut cur = root.to_path_buf();
        for comp in dirs {
            cur.push(comp);
            check_real_dir(&cur)?;
        }
        Ok(cur)
    }

    fn confirm_contained(root: &Path, target: &Path) -> io::Result<()> {
        let canon_root = std::fs::canonicalize(root)?;
        let canon_target = std::fs::canonicalize(target)?;
        if !canon_target.starts_with(&canon_root) {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} resolves outside {}", target.display(), root.display()),
            ));
        }
        Ok(())
    }

    pub(super) fn open_regular_under(root: &Path, comps: &[&OsStr]) -> io::Result<File> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = verify_chain(root, parents)?;
        let full = dir.join(leaf);
        let mut options = std::fs::OpenOptions::new();
        options
            .access_mode(GENERIC_READ | FILE_WRITE_ATTRIBUTES)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
        let file = options.open(&full)?;
        let meta = file.metadata()?;
        if is_reparse(&meta) || !meta.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a regular file", full.display()),
            ));
        }
        // re-check the ancestor chain and canonical containment after opening so a concurrent
        // directory-to-junction swap cannot redirect the open outside the cache
        verify_chain(root, parents)?;
        confirm_contained(root, &full)?;
        Ok(file)
    }

    pub(super) fn open_existing_lock_under(
        root: &Path,
        comps: &[&OsStr],
    ) -> io::Result<Option<File>> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = match verify_chain(root, parents) {
            Ok(d) => d,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        let full = dir.join(leaf);
        let mut options = std::fs::OpenOptions::new();
        options
            .access_mode(GENERIC_READ | GENERIC_WRITE)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
        let file = match options.open(&full) {
            Ok(f) => f,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        let meta = file.metadata()?;
        if is_reparse(&meta) || !meta.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a regular file", full.display()),
            ));
        }
        verify_chain(root, parents)?;
        confirm_contained(root, &full)?;
        Ok(Some(file))
    }

    pub(super) fn remove_regular_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let (leaf, parents) = comps.split_last().expect("non-empty components");
        let dir = verify_chain(root, parents)?;
        let full = dir.join(leaf);
        let meta = std::fs::symlink_metadata(&full)?;
        if is_reparse(&meta) || !meta.is_file() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("refusing to remove non-regular {}", full.display()),
            ));
        }
        confirm_contained(root, &full)?;
        std::fs::remove_file(&full)
    }

    pub(super) fn verify_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        let _dir = verify_chain(root, comps)?;
        Ok(())
    }

    pub(super) fn ensure_real_dir_under(root: &Path, comps: &[&OsStr]) -> io::Result<()> {
        std::fs::create_dir_all(root)?;
        let root_meta = std::fs::metadata(root)?;
        if !root_meta.is_dir() {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                format!("{} is not a directory", root.display()),
            ));
        }
        let mut cur = root.to_path_buf();
        for comp in comps {
            cur.push(comp);
            match std::fs::symlink_metadata(&cur) {
                Ok(meta) => {
                    if is_reparse(&meta) || !meta.is_dir() {
                        return Err(io::Error::new(
                            ErrorKind::InvalidInput,
                            format!("{} is not a real directory", cur.display()),
                        ));
                    }
                }
                Err(e) if e.kind() == ErrorKind::NotFound => {
                    match std::fs::create_dir(&cur) {
                        Ok(()) => {}
                        Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
                        Err(err) => return Err(err),
                    }
                    check_real_dir(&cur)?;
                }
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::io::Read;
    use std::path::Path;
    use std::time::{Duration, SystemTime};

    use super::{
        CacheDir, ensure_real_dir_under, open_existing_lock_under, open_regular_under,
        remove_regular_under, touch_if_stale, verify_real_dir_under,
    };

    fn age(path: &Path, ago: Duration) -> SystemTime {
        let when = SystemTime::now() - ago;
        std::fs::File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(when)
            .unwrap();
        std::fs::metadata(path).unwrap().modified().unwrap()
    }

    #[test]
    fn a_stale_regular_file_is_read_and_refreshed_through_its_handle() {
        let t = tempfile::tempdir().unwrap();
        let sub = CacheDir::under(t.path(), Path::new("models").join("0123456789abcdef0123"));
        sub.ensure_dir().unwrap();
        let path = sub.path().join("entry");
        std::fs::write(&path, "cached").unwrap();
        let old = age(&path, Duration::from_secs(2 * 86_400));
        let mut file = sub.open_regular("entry").unwrap();
        let mut text = String::new();
        file.read_to_string(&mut text).unwrap();
        assert_eq!(text, "cached");
        touch_if_stale(&file);
        assert!(std::fs::metadata(&path).unwrap().modified().unwrap() > old);

        // a recent file keeps its time
        let recent = age(&path, Duration::from_secs(60));
        touch_if_stale(&sub.open_regular("entry").unwrap());
        assert_eq!(
            std::fs::metadata(&path).unwrap().modified().unwrap(),
            recent
        );
    }

    #[test]
    fn traversal_escapes_and_empty_relative_paths_are_refused() {
        let t = tempfile::tempdir().unwrap();
        let outside = t.path().join("outside");
        std::fs::write(&outside, "secret").unwrap();
        let cache = t.path().join("cache");
        std::fs::create_dir_all(&cache).unwrap();

        assert!(open_regular_under(&cache, Path::new("")).is_err());
        assert!(open_regular_under(&cache, Path::new("../outside")).is_err());
        assert!(open_regular_under(&cache, Path::new("a/../outside")).is_err());
        assert!(open_regular_under(&cache, Path::new("./entry")).is_err());
        assert!(open_regular_under(&cache, &outside).is_err());
        assert!(ensure_real_dir_under(&cache, Path::new("../escape")).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn symlinks_at_the_leaf_parent_or_intermediate_ancestor_are_refused_and_left_untouched() {
        use std::os::unix::fs::symlink;
        let t = tempfile::tempdir().unwrap();
        let external = t.path().join("external");
        let key = "0123456789abcdefabcd";
        let filename = "0123456789abcdef-0123456789abcdef01234567.metalarchive";
        std::fs::create_dir_all(external.join(key)).unwrap();
        let actual = external.join(key).join(filename);
        std::fs::write(&actual, "outside the cache").unwrap();
        let old = age(&actual, Duration::from_secs(2 * 86_400));

        let cache = t.path().join("cache");
        std::fs::create_dir_all(&cache).unwrap();

        // intermediate directory symlink: cache/models -> external
        symlink(&external, cache.join("models")).unwrap();
        let rel = Path::new("models").join(key).join(filename);
        assert!(open_regular_under(&cache, &rel).is_err());
        assert!(remove_regular_under(&cache, &rel).is_err());
        assert!(verify_real_dir_under(&cache, &Path::new("models").join(key)).is_err());
        assert!(ensure_real_dir_under(&cache, &Path::new("models").join(key)).is_err());
        let dir = CacheDir::under(&cache, Path::new("models").join(key));
        assert!(dir.open_regular(filename).is_err());
        assert!(dir.remove_regular(filename).is_err());
        assert!(dir.ensure_dir().is_err());

        // leaf symlink inside a real directory
        std::fs::create_dir_all(cache.join("inputs")).unwrap();
        symlink(&actual, cache.join("inputs").join("leaf.json")).unwrap();
        assert!(open_regular_under(&cache, Path::new("inputs/leaf.json")).is_err());
        assert!(remove_regular_under(&cache, Path::new("inputs/leaf.json")).is_err());
        assert!(open_existing_lock_under(&cache, Path::new("inputs/leaf.json")).is_err());

        // direct parent symlink: cache/ptx -> external/key
        symlink(external.join(key), cache.join("ptx")).unwrap();
        assert!(open_regular_under(&cache, &Path::new("ptx").join(filename)).is_err());
        assert!(ensure_real_dir_under(&cache, Path::new("ptx")).is_err());

        // FIFO planted inside a real directory
        let fifo = cache.join("inputs").join("fifo");
        let c = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(c.as_ptr(), 0o600) }, 0);
        assert!(open_regular_under(&cache, Path::new("inputs/fifo")).is_err());

        // external file must still exist with its original mtime
        assert_eq!(
            std::fs::read_to_string(&actual).unwrap(),
            "outside the cache"
        );
        assert_eq!(std::fs::metadata(&actual).unwrap().modified().unwrap(), old);
    }

    #[test]
    fn open_existing_lock_under_returns_none_when_absent_and_opens_when_present() {
        let t = tempfile::tempdir().unwrap();
        assert!(
            open_existing_lock_under(t.path(), Path::new("build.lock"))
                .unwrap()
                .is_none()
        );
        assert!(
            open_existing_lock_under(t.path(), Path::new("code/write.lock"))
                .unwrap()
                .is_none()
        );
        std::fs::write(t.path().join("build.lock"), b"").unwrap();
        assert!(
            open_existing_lock_under(t.path(), Path::new("build.lock"))
                .unwrap()
                .is_some()
        );
    }
}
