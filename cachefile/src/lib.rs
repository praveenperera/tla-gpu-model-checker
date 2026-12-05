//! Opens files a warpspec cache owns, and refreshes their least recently used order, without
//! ever following a symlink out of the cache
//!
//! Eviction, `cache prune` and `cache clean` own only regular files and real directories, and
//! leave a symlink alone as a foreign entry. A warm hit holds to the same rule: it reads a file
//! only through a handle opened on the regular file at the path itself, and refreshes the
//! modification time through that same handle, so a symlink planted in the cache never lets a
//! hit read or touch a file outside it

use std::fs::File;
use std::io;
use std::path::Path;
use std::time::{Duration, SystemTime};

/// How old a cache file's modification time may grow before a warm hit refreshes it
pub const TOUCH_AFTER: Duration = Duration::from_secs(3600);

/// Opens the regular file at `path` for reading, refusing a symlink at `path` or at its parent
/// directory and anything but a regular file there (a FIFO, socket or device)
///
/// The file is opened with the right to set its times, where the platform asks for one, so
/// [`touch_if_stale`] can refresh it through the returned handle
pub fn open_regular(path: &Path) -> io::Result<File> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        let meta = std::fs::symlink_metadata(parent)?;
        if !meta.is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("{} is not a real directory", parent.display()),
            ));
        }
    }
    let file = no_follow().open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{} is not a regular file", path.display()),
        ));
    }
    Ok(file)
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

/// Read access that never follows a symlink at the final path component; `O_NONBLOCK` keeps a
/// FIFO planted there from blocking the open
#[cfg(unix)]
fn no_follow() -> std::fs::OpenOptions {
    use std::os::unix::fs::OpenOptionsExt;
    let mut options = std::fs::OpenOptions::new();
    options
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    options
}

/// Read access plus the right to set times, opening a reparse point (a symlink or junction)
/// itself rather than its target, which [`open_regular`] then refuses as not a regular file
#[cfg(windows)]
fn no_follow() -> std::fs::OpenOptions {
    use std::os::windows::fs::OpenOptionsExt;
    const GENERIC_READ: u32 = 0x8000_0000;
    const FILE_WRITE_ATTRIBUTES: u32 = 0x0100;
    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
    let mut options = std::fs::OpenOptions::new();
    options
        .access_mode(GENERIC_READ | FILE_WRITE_ATTRIBUTES)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
    options
}

#[cfg(test)]
mod tests {
    use std::io::Read;
    use std::time::{Duration, SystemTime};

    use super::{open_regular, touch_if_stale};

    fn age(path: &std::path::Path, ago: Duration) -> SystemTime {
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
        let path = t.path().join("entry");
        std::fs::write(&path, "cached").unwrap();
        let old = age(&path, Duration::from_secs(2 * 86_400));
        let mut file = open_regular(&path).unwrap();
        let mut text = String::new();
        file.read_to_string(&mut text).unwrap();
        assert_eq!(text, "cached");
        touch_if_stale(&file);
        assert!(std::fs::metadata(&path).unwrap().modified().unwrap() > old);

        // a recent file keeps its time
        let recent = age(&path, Duration::from_secs(60));
        touch_if_stale(&open_regular(&path).unwrap());
        assert_eq!(
            std::fs::metadata(&path).unwrap().modified().unwrap(),
            recent
        );
    }

    #[cfg(unix)]
    #[test]
    fn symlinks_at_the_file_or_its_directory_are_refused_and_left_untouched() {
        use std::os::unix::fs::symlink;
        let t = tempfile::tempdir().unwrap();
        let outside = t.path().join("outside");
        std::fs::write(&outside, "secret").unwrap();
        let old = age(&outside, Duration::from_secs(2 * 86_400));

        let cache = t.path().join("cache");
        std::fs::create_dir_all(&cache).unwrap();
        let link = cache.join("entry");
        symlink(&outside, &link).unwrap();
        assert!(open_regular(&link).is_err());

        let dir_link = t.path().join("linked");
        symlink(t.path(), &dir_link).unwrap();
        assert!(open_regular(&dir_link.join("outside")).is_err());

        let fifo = cache.join("fifo");
        let c = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(c.as_ptr(), 0o600) }, 0);
        assert!(open_regular(&fifo).is_err());

        assert_eq!(
            std::fs::metadata(&outside).unwrap().modified().unwrap(),
            old
        );
    }
}
