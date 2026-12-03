//! The physical memory the system has available, which sizes the liveness graph's budget and
//! the spill tier's default `--spill-ram`. warpspec-metal includes this file by path for the
//! Metal spill tier's default

/// Bytes of physical memory available now on Linux: `MemAvailable` from `/proc/meminfo`, or
/// less when the process's cgroup leaves it less, as a container's memory limit does
#[cfg(target_os = "linux")]
pub fn available() -> Option<u64> {
    let mem = std::fs::read_to_string("/proc/meminfo").ok().and_then(|info| {
        let line = info.lines().find(|l| l.starts_with("MemAvailable:"))?;
        let kb: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
        kb.checked_mul(1024)
    });
    let group = std::fs::read_to_string("/proc/self/cgroup").ok().and_then(|g| cgroup::headroom(&g, |p| std::fs::read_to_string(p).ok()));
    match (mem, group) {
        (Some(m), Some(g)) => Some(m.min(g)),
        (m, g) => m.or(g),
    }
}

/// The memory a Linux cgroup leaves a process, read from cgroupfs: `/proc/meminfo` reports the
/// machine's memory, so inside a container with a memory limit it promises memory the
/// limit's OOM kill comes before
#[cfg(any(target_os = "linux", test))]
mod cgroup {
    /// A limit at or past this is no limit: cgroup v1 writes "unlimited" as about 2^63
    const UNLIMITED: u64 = 1 << 62;

    /// The least headroom, limit less usage, of the memory cgroups `cgroup` (the text of
    /// `/proc/self/cgroup`) names and their ancestors, reading each file with `read`; None
    /// when none of them sets a limit. Usage leaves out the inactive page cache, which the
    /// kernel reclaims before it kills anything, as container runtimes count it
    pub(super) fn headroom(cgroup: &str, read: impl Fn(&str) -> Option<String>) -> Option<u64> {
        let mut least: Option<u64> = None;
        for line in cgroup.lines() {
            let mut f = line.splitn(3, ':');
            let (Some(_), Some(controllers), Some(path)) = (f.next(), f.next(), f.next()) else {
                continue;
            };
            let (root, files) = if controllers.is_empty() {
                ("/sys/fs/cgroup", ["memory.max", "memory.current", "inactive_file"])
            } else if controllers.split(',').any(|c| c == "memory") {
                ("/sys/fs/cgroup/memory", ["memory.limit_in_bytes", "memory.usage_in_bytes", "total_inactive_file"])
            } else {
                continue;
            };

            // the group and each group above it, as any of their limits holds; a group outside
            // this cgroup namespace's mount is not there to read, and its root stands for it
            let mut dir = path.trim_end_matches('/').to_string();
            loop {
                let base = format!("{root}{dir}");
                if let Some(h) = read(&format!("{base}/{}", files[0])).and_then(|l| limit(&l)).map(|l| {
                    let usage = read(&format!("{base}/{}", files[1])).and_then(|u| u.trim().parse::<u64>().ok()).unwrap_or(0);
                    let cache = read(&format!("{base}/memory.stat")).and_then(|st| stat(&st, files[2])).unwrap_or(0);
                    l.saturating_sub(usage.saturating_sub(cache))
                }) {
                    least = Some(least.map_or(h, |m| m.min(h)));
                }
                match dir.rfind('/') {
                    Some(i) => dir.truncate(i),
                    None => break,
                }
            }
        }
        least
    }

    /// A limit file's bytes: None for "max" (v2) or past `UNLIMITED` (v1)
    fn limit(text: &str) -> Option<u64> {
        text.trim().parse::<u64>().ok().filter(|&l| l < UNLIMITED)
    }

    /// The value of `key` in a `memory.stat` file
    fn stat(text: &str, key: &str) -> Option<u64> {
        text.lines().find_map(|l| l.strip_prefix(key)?.strip_prefix(' ')?.trim().parse().ok())
    }
}

/// Bytes of physical memory available now: `ullAvailPhys` from `GlobalMemoryStatusEx`
#[cfg(windows)]
pub fn available() -> Option<u64> {
    /// MEMORYSTATUSEX
    #[repr(C)]
    struct MemoryStatusEx {
        length: u32,
        memory_load: u32,
        total_phys: u64,
        avail_phys: u64,
        total_page_file: u64,
        avail_page_file: u64,
        total_virtual: u64,
        avail_virtual: u64,
        avail_extended_virtual: u64,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GlobalMemoryStatusEx(buffer: *mut MemoryStatusEx) -> i32;
    }

    let mut status = MemoryStatusEx {
        length: size_of::<MemoryStatusEx>() as u32,
        memory_load: 0,
        total_phys: 0,
        avail_phys: 0,
        total_page_file: 0,
        avail_page_file: 0,
        total_virtual: 0,
        avail_virtual: 0,
        avail_extended_virtual: 0,
    };
    // SAFETY: the buffer is a MEMORYSTATUSEX with dwLength set, as the call requires
    let ok = unsafe { GlobalMemoryStatusEx(&mut status) } != 0;
    ok.then_some(status.avail_phys)
}

/// Bytes of physical memory available now on macOS: the free (speculative included) and
/// inactive pages of `host_statistics64`, which the kernel hands out without swapping. Apple
/// silicon's GPU allocates from the same memory
#[cfg(target_os = "macos")]
pub fn available() -> Option<u64> {
    /// `vm_statistics64`, of which only the page counts at the front are read
    #[repr(C)]
    struct VmStatistics64 {
        free_count: u32,
        active_count: u32,
        inactive_count: u32,
        wire_count: u32,
        /// The other 34 words of its 152 bytes
        rest: [u32; 34],
    }

    /// HOST_VM_INFO64
    const HOST_VM_INFO64: i32 = 4;

    unsafe extern "C" {
        fn mach_host_self() -> u32;
        fn mach_task_self() -> u32;
        fn mach_port_deallocate(task: u32, name: u32) -> i32;
        fn host_statistics64(host: u32, flavor: i32, info: *mut i32, count: *mut u32) -> i32;
        fn host_page_size(host: u32, size: *mut usize) -> i32;
    }

    let mut st = VmStatistics64 {
        free_count: 0,
        active_count: 0,
        inactive_count: 0,
        wire_count: 0,
        rest: [0; 34],
    };
    // HOST_VM_INFO64_COUNT, the struct's size in 32-bit words
    let mut count = (size_of::<VmStatistics64>() / 4) as u32;
    let mut page = 0usize;
    // SAFETY: the buffer is a vm_statistics64 of `count` words and `page` a vm_size_t, as the
    // calls require; the host port right mach_host_self added is given back
    let ok = unsafe {
        let host = mach_host_self();
        let ok = host_statistics64(host, HOST_VM_INFO64, (&raw mut st).cast(), &mut count) == 0
            && host_page_size(host, &mut page) == 0;
        mach_port_deallocate(mach_task_self(), host);
        ok
    };
    ok.then(|| (u64::from(st.free_count) + u64::from(st.inactive_count)) * page as u64)
}

/// Unknown on other systems, where the callers fall back to no budget or ask for one
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub fn available() -> Option<u64> {
    None
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    /// `cgroup::headroom` over files held in a map
    fn headroom(cgroup: &str, files: &[(&str, &str)]) -> Option<u64> {
        let files: HashMap<&str, &str> = files.iter().copied().collect();
        super::cgroup::headroom(cgroup, |p| files.get(p).map(|s| s.to_string()))
    }

    const MIB: u64 = 1 << 20;

    #[test]
    fn a_cgroup_v2_limit_leaves_its_headroom() {
        let files = [
            ("/sys/fs/cgroup/memory.max", "104857600\n"),
            ("/sys/fs/cgroup/memory.current", "41943040\n"),
            ("/sys/fs/cgroup/memory.stat", "anon 31457280\nfile 10485760\ninactive_file 10485760\n"),
        ];
        // a container in its own cgroup namespace: 100 MiB, of which 30 MiB is in use beyond
        // the inactive page cache
        assert_eq!(headroom("0::/\n", &files), Some(70 * MIB));
    }

    #[test]
    fn the_tightest_cgroup_v2_ancestor_wins() {
        let files = [
            ("/sys/fs/cgroup/a/memory.max", "max\n"),
            ("/sys/fs/cgroup/a/memory.current", "1000\n"),
            ("/sys/fs/cgroup/a/b/memory.max", "2147483648\n"),
            ("/sys/fs/cgroup/a/b/memory.current", "1073741824\n"),
            ("/sys/fs/cgroup/a/b/c/memory.max", "max\n"),
            ("/sys/fs/cgroup/a/b/c/memory.current", "5\n"),
        ];
        assert_eq!(headroom("0::/a/b/c\n", &files), Some(1024 * MIB));
        // no limit anywhere
        let open = [("/sys/fs/cgroup/memory.max", "max\n"), ("/sys/fs/cgroup/memory.current", "9\n")];
        assert_eq!(headroom("0::/\n", &open), None);
        assert_eq!(headroom("", &open), None);
    }

    #[test]
    fn a_cgroup_v1_limit_leaves_its_headroom_and_its_sentinel_none() {
        let cgroup = "12:cpu,cpuacct:/docker/x\n7:memory:/docker/x\n1:name=systemd:/docker/x\n";
        let files = [
            ("/sys/fs/cgroup/memory/docker/x/memory.limit_in_bytes", "268435456\n"),
            ("/sys/fs/cgroup/memory/docker/x/memory.usage_in_bytes", "167772160\n"),
            ("/sys/fs/cgroup/memory/docker/x/memory.stat", "cache 0\ntotal_inactive_file 67108864\n"),
            ("/sys/fs/cgroup/memory/docker/memory.limit_in_bytes", "9223372036854771712\n"),
            ("/sys/fs/cgroup/memory/memory.limit_in_bytes", "9223372036854771712\n"),
        ];
        assert_eq!(headroom(cgroup, &files), Some(160 * MIB));
        let unlimited = [
            ("/sys/fs/cgroup/memory/memory.limit_in_bytes", "9223372036854771712\n"),
            ("/sys/fs/cgroup/memory/memory.usage_in_bytes", "4096\n"),
        ];
        assert_eq!(headroom("7:memory:/\n", &unlimited), None);
    }

    #[test]
    fn usage_past_the_limit_leaves_nothing() {
        let files = [("/sys/fs/cgroup/memory.max", "1000\n"), ("/sys/fs/cgroup/memory.current", "5000\n")];
        assert_eq!(headroom("0::/\n", &files), Some(0));
    }

    #[test]
    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    fn available_memory_is_read() {
        let bytes = super::available().expect("this system reports its available memory");
        // every machine that runs the tests has more than 16 MiB free
        assert!(bytes > 16 << 20, "{bytes} bytes available");
    }
}
