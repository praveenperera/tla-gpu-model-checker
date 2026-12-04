//! The zero-rustc runner run inside `warpspec` itself rather than as a `warpspec __runner`
//! child: the host drivers search the model Cranelift compiled (or the code cache held) in
//! this process, with their stdout and stderr captured at the file descriptors, so the check
//! reads exactly what the child would have printed
//!
//! - the drivers' JSON, their log and any `Print` or `PrintT` output are captured whole, as
//!   the child's pipes were, and the run passes when the drivers return 0, as the child's
//!   exit status did
//! - an error prints as the child printed it, a color-eyre report after `Error:`, and a panic
//!   through color-eyre's panic hook, which is this process's only while the drivers run
//! - Ctrl-C, SIGTERM and the rest kill `warpspec` itself, as they killed the child and then
//!   `warpspec` (`crate::proc`); a run that saves checkpoints, which pauses on them instead,
//!   still runs as a child, as does every run off Unix and every run with
//!   `WARPSPEC_ISOLATE_RUNNER=1`
//!
//! Capturing swaps file descriptors 1 and 2 for pipes, so nothing else in this process may
//! print while the drivers run; `warpspec check` prints nothing until the run ends

use std::ffi::OsString;
use std::path::Path;

use super::code_cache::CodeCache;
use super::jit;
use crate::runner::ZeroModel;

/// The variable that keeps the runner in a child process of its own
pub const ENV_ISOLATE: &str = "WARPSPEC_ISOLATE_RUNNER";

/// What the drivers printed, and whether the run passed, as a child's exit status says
pub struct Captured {
    pub success: bool,
    pub stdout: String,
    pub stderr: String,
}

/// Whether this platform and environment run the zero-rustc runner in this process
pub fn available() -> bool {
    cfg!(unix) && std::env::var_os(ENV_ISOLATE).is_none_or(|v| v.is_empty() || v == "0")
}

/// Runs the drivers in this process with `args`, the runner's command line after the
/// program name, over `model`, with the code cache at `cache` when there is one. An error
/// means the run never started, so it may still run as a child
pub fn run(
    model: &ZeroModel,
    cache: Option<&Path>,
    args: Vec<OsString>,
) -> std::io::Result<Captured> {
    let capture = capture::Capture::start()?;
    let (model, cache) = (model.clone(), cache.map(Path::to_path_buf));
    let ran = std::thread::Builder::new()
        .name("runner".into())
        // as a runner's main thread has, and more: the drivers recurse as the model nests
        .stack_size(64 << 20)
        .spawn(move || drivers(&model, cache.as_deref(), args))
        .and_then(|t| {
            t.join()
                .map_err(|_| std::io::Error::other("the runner thread panicked"))
        });
    let (stdout, stderr) = capture.finish()?;
    Ok(Captured {
        success: ran?,
        stdout: String::from_utf8_lossy(&stdout).into_owned(),
        stderr: String::from_utf8_lossy(&stderr).into_owned(),
    })
}

/// Installs the model and runs the drivers, printing an error or a panic as the runner
/// process does; whether the run passed
fn drivers(model: &ZeroModel, cache: Option<&Path>, args: Vec<OsString>) -> bool {
    let (panic_hook, eyre_hook) = color_eyre::config::HookBuilder::default().into_hooks();
    // the first run installs it; it only formats reports, which nothing else in `warpspec`
    // prints with `{:?}`
    let _ = eyre_hook.install();
    let ours = std::panic::take_hook();
    std::panic::set_hook(panic_hook.into_panic_hook());
    let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(
        || -> color_eyre::Result<u8> {
            let code = cache
                .map(CodeCache::new)
                .transpose()
                .map_err(|e| color_eyre::eyre::eyre!(e))?;
            jit::install(&model.model, &model.description, code.as_ref())?;
            let argv = std::iter::once(OsString::from("warpspec-runner")).chain(args);
            tla_gpu_host::embedded::<super::NoModels, _, _>(argv)
        },
    ));
    std::panic::set_hook(ours);
    match run {
        Ok(Ok(code)) => code == 0,
        Ok(Err(e)) => {
            // as a `fn main() -> Result` runner prints its error
            eprintln!("Error: {e:?}");
            false
        }
        // the hook printed it
        Err(_) => false,
    }
}

#[cfg(unix)]
mod capture {
    use std::io::{self, Read, Write as _};
    use std::os::fd::{AsRawFd, RawFd};
    use std::thread::JoinHandle;

    /// Descriptors 1 and 2 swapped for pipes, each drained by a thread of its own
    pub(super) struct Capture {
        /// The descriptors 1 and 2 were, to put back
        saved: [RawFd; 2],
        readers: Option<[JoinHandle<io::Result<Vec<u8>>>; 2]>,
    }

    impl Capture {
        pub(super) fn start() -> io::Result<Self> {
            io::stdout().flush()?;
            let (out_fd, out) = swap(1)?;
            let (err_fd, err) = match swap(2) {
                Ok(x) => x,
                Err(e) => {
                    restore(&[out_fd]);
                    return Err(e);
                }
            };
            Ok(Capture {
                saved: [out_fd, err_fd],
                readers: Some([out, err]),
            })
        }

        /// Puts the descriptors back, closing the pipes, and gives what each held
        pub(super) fn finish(mut self) -> io::Result<(Vec<u8>, Vec<u8>)> {
            let _ = io::stdout().flush();
            restore(&self.saved);
            self.saved = [-1; 2];
            let [o, e] = self.readers.take().expect("finished once");
            let join = |h: JoinHandle<io::Result<Vec<u8>>>| {
                h.join()
                    .map_err(|_| io::Error::other("an output reader panicked"))?
            };
            Ok((join(o)?, join(e)?))
        }
    }

    impl Drop for Capture {
        fn drop(&mut self) {
            if self.saved != [-1; 2] {
                let _ = io::stdout().flush();
                restore(&self.saved);
            }
        }
    }

    /// Points descriptor `fd` at a new pipe drained by a thread of its own: a copy of what
    /// `fd` was, and the thread
    fn swap(fd: RawFd) -> io::Result<(RawFd, JoinHandle<io::Result<Vec<u8>>>)> {
        let (mut r, w) = io::pipe()?;
        // SAFETY: fcntl takes a descriptor only
        let saved = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 3) };
        if saved < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: dup2 takes descriptors only, and on failure leaves `fd` as it was
        if unsafe { libc::dup2(w.as_raw_fd(), fd) } < 0 {
            let e = io::Error::last_os_error();
            // SAFETY: `saved` is the copy made above, which nothing else holds
            unsafe { libc::close(saved) };
            return Err(e);
        }
        // descriptor `fd` holds the pipe's write end now
        drop(w);
        let reader = std::thread::spawn(move || {
            let mut buf = Vec::new();
            r.read_to_end(&mut buf).map(|_| buf)
        });
        Ok((saved, reader))
    }

    /// Puts each saved descriptor back as 1, then 2, and closes the copy
    fn restore(saved: &[RawFd]) {
        for (k, &s) in saved.iter().enumerate() {
            if s >= 0 {
                // SAFETY: `s` is the copy `start` made of descriptor k + 1
                unsafe {
                    libc::dup2(s, k as RawFd + 1);
                    libc::close(s);
                }
            }
        }
    }
}

#[cfg(not(unix))]
mod capture {
    use std::io;

    pub(super) struct Capture;

    impl Capture {
        pub(super) fn start() -> io::Result<Self> {
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "the runner runs in-process on Unix only",
            ))
        }

        pub(super) fn finish(self) -> io::Result<(Vec<u8>, Vec<u8>)> {
            Ok((Vec::new(), Vec::new()))
        }
    }
}
