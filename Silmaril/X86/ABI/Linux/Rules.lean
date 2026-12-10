module

public import Silmaril.X86.ABI.Linux.Memory

/-! Declarative user-object envelopes. These are logical operands, including
padding and optional fields, not a trace of the kernel's loads and stores. -/

@[expose] public section

namespace Silmaril.X86.ABI.Linux

inductive Size where
  | fixed (bytes : Nat)
  | count (arg : Slot) (stride : Nat := 1) (header : Nat := 0)
  /-- Capacity on entry, bounded by the logical transfer count on success. -/
  | transfer (arg : Slot) (stride : Nat := 1) (header : Nat := 0)
  | pages (arg : Slot)
  | fdset | mountId | cpuMask
  deriving Repr, DecidableEq

inductive Rule where
  | region (arg : Slot) (dir : Direction) (size : Size) (nullable : Bool := false)
  | path (arg : Slot) (nullable : Bool := false)
  | strings (arg : Slot)
  | vectors (arg count : Slot) (dir : Direction)
  | socketOutput (arg len : Slot) (nullable : Bool := false)
  | message (arg : Slot) (receive : Bool)
  | messages (receive : Bool)
  | mmap (packed : Bool)
  | virtual | shadowToken | msgCopy
  | maskPair (arg : Slot)
  | sized (arg : Slot) (dir : Direction) (sizeOffset defaultSize : Nat)
  | handle (arg : Slot) (output : Bool)
  | xattr (get : Bool)
  | capability (get : Bool)
  | command (arg : Slot)
  | clone
  | ignored (arg : Slot)
  | external (what : String)
  deriving Repr, DecidableEq

def Rule.covers (r : Rule) (i : Slot) : Bool :=
  match r with
  | .region j .. | .path j .. | .strings j | .vectors j .. | .message j .. | .ignored j =>
    i == j
  | .socketOutput j k _ => i == j || i == k
  | .maskPair j | .sized j .. | .handle j .. => i == j
  | .xattr _ => i == 4
  | .capability _ => i == 0 || i == 1
  | .clone => i == 2 || i == 3 || i == 4
  | .messages _ => i == 1
  | .mmap packed => packed && i == 0
  | .virtual | .shadowToken | .msgCopy | .command _ | .external _ => false

namespace Rules

def rd (i : Slot) (n : Nat) (optional : Bool := false) : Rule :=
  .region i .input (.fixed n) optional

def wr (i : Slot) (n : Nat) (optional : Bool := false) : Rule :=
  .region i .output (.fixed n) optional

def rw (i : Slot) (n : Nat) (optional : Bool := false) : Rule :=
  .region i .inout (.fixed n) optional

def kernelWord (s : Signature) : Nat := s.mode.regBits / 8

def timespec (s : Signature) : Nat :=
  if s.mode == .i386 && !s.name.endsWith "64" then 8 else 16

def files (s : Signature) : Option (List Rule) :=
  let stat := if s.mode == .i386 then 64 else 144
  let statfs := if s.mode == .i386 then 64 else 120
  match s.name with
  | "open" | "creat" | "access" | "chdir" | "chroot" | "chmod" | "chown" | "chown32"
  | "lchown" | "lchown32" | "mkdir" | "mknod" | "rmdir" | "unlink" | "truncate"
  | "truncate64" | "umount" | "umount2" | "swapon" | "swapoff" | "memfd_create"
  | "fsopen" | "delete_module" | "mq_unlink" => some [.path 0]
  | "acct" => some [.path 0 true]
  | "openat" | "mkdirat" | "mknodat" | "fchownat" | "unlinkat" | "fchmodat" | "fchmodat2"
  | "faccessat" | "faccessat2" | "inotify_add_watch" | "open_tree" | "fspick"
  | "finit_module" | "fremovexattr" => some [.path 1]
  | "link" | "rename" | "symlink" | "pivot_root" | "removexattr" | "lremovexattr" =>
    some [.path 0, .path 1]
  | "renameat" | "renameat2" | "linkat" | "move_mount" | "removexattrat" =>
    some [.path 1, .path 3]
  | "symlinkat" => some [.path 0, .path 2]
  | "openat2" | "file_setattr" => some [.path 1, .region 2 .input (.count 3)]
  | "file_getattr" => some [.path 1, .region 2 .output (.count 3)]
  | "open_tree_attr" | "mount_setattr" => some [.path 1, .region 3 .input (.count 4)]
  | "fanotify_mark" => some [.path (if s.mode == .i386 then 5 else 4) true]
  | "stat" | "lstat" => some [.path 0, wr 1 stat]
  | "fstat" => some [wr 1 stat]
  | "newfstatat" => some [.path 1 true, wr 2 stat]
  | "statx" => some [.path 1 true, wr 4 256]
  | "stat64" | "lstat64" => some [.path 0, wr 1 96]
  | "fstat64" => some [wr 1 96]
  | "fstatat64" => some [.path 1 true, wr 2 96]
  | "oldstat" | "oldlstat" => some [.path 0, wr 1 32]
  | "oldfstat" => some [wr 1 32]
  | "statfs" => some [.path 0, wr 1 statfs]
  | "fstatfs" => some [wr 1 statfs]
  | "statfs64" => some [.path 0, .region 2 .output (.count 1)]
  | "fstatfs64" => some [.region 2 .output (.count 1)]
  | "readlink" => some [.path 0, .region 1 .output (.transfer 2)]
  | "readlinkat" => some [.path 1, .region 2 .output (.transfer 3)]
  | "setxattr" | "lsetxattr" => some [.path 0, .path 1, .region 2 .input (.count 3)]
  | "fsetxattr" => some [.path 1, .region 2 .input (.count 3)]
  | "getxattr" | "lgetxattr" => some [.path 0, .path 1, .region 2 .output (.transfer 3)]
  | "fgetxattr" => some [.path 1, .region 2 .output (.transfer 3)]
  | "listxattr" | "llistxattr" => some [.path 0, .region 1 .output (.transfer 2)]
  | "flistxattr" => some [.region 1 .output (.transfer 2)]
  | "listxattrat" => some [.path 1, .region 3 .output (.transfer 4)]
  | "setxattrat" | "getxattrat" =>
    some [.path 1 true, .path 3, .xattr (s.name == "getxattrat")]
  | "name_to_handle_at" => some [.path 1, .handle 2 true, .region 3 .output .mountId]
  | "open_by_handle_at" => some [.handle 1 false]
  | "ustat" => some [wr 1 (if s.mode == .i386 then 20 else 32)]
  | "execve" => some [.path 0, .strings 1, .strings 2]
  | "execveat" => some [.path 1, .strings 2, .strings 3]
  | _ => none

def io (s : Signature) : Option (List Rule) :=
  match s.name with
  | "read" | "pread64" | "getdents" | "getdents64" => some [.region 1 .output (.transfer 2)]
  | "write" | "pwrite64" => some [.region 1 .input (.transfer 2)]
  | "readv" | "preadv" | "preadv2" => some [.vectors 1 2 .output]
  | "writev" | "pwritev" | "pwritev2" => some [.vectors 1 2 .input]
  | "vmsplice" => some [.vectors 1 2 .inout, .external "pipe direction"]
  | "process_vm_readv" | "process_vm_writev" =>
    some [.vectors 1 2 (if s.name == "process_vm_readv" then .output else .input),
      .region 3 .input (.count 4 (2 * s.mode.pointerBytes)), .external "remote address space"]
  | "getrandom" | "getcwd" => some [.region 0 .output (.transfer 1)]
  | "pipe" | "pipe2" => some [wr 0 8]
  | "socketpair" => some [wr 3 8]
  | "sendfile" => some [rw 2 (kernelWord s) true]
  | "sendfile64" => some [rw 2 8 true]
  | "splice" | "copy_file_range" => some [rw 1 8 true, rw 3 8 true]
  | "_llseek" => some [wr 3 8]
  | "bind" | "connect" => some [.region 1 .input (.count 2)]
  | "accept" | "accept4" => some [.socketOutput 1 2 true]
  | "getsockname" | "getpeername" => some [.socketOutput 1 2]
  | "recvfrom" => some [.region 1 .output (.transfer 2), .socketOutput 4 5 true]
  | "sendto" => some [.region 1 .input (.transfer 2), .region 4 .input (.count 5) true]
  | "setsockopt" => some [.region 3 .input (.count 4), .external "protocol and option"]
  | "getsockopt" => some [.socketOutput 3 4, .external "protocol and option"]
  | "sendmsg" => some [.message 1 false]
  | "recvmsg" => some [.message 1 true]
  | "sendmmsg" => some [.messages false]
  | "recvmmsg" | "recvmmsg_time64" => some [.messages true, rw 4 (timespec s) true]
  | "poll" => some [.region 0 .inout (.count 1 8)]
  | "ppoll" | "ppoll_time64" =>
    some [.region 0 .inout (.count 1 8), rw 2 (timespec s) true, .region 3 .input (.count 4) true]
  | "epoll_wait" => some [.region 1 .output (.transfer 2 12)]
  | "epoll_pwait" | "epoll_pwait2" =>
    some ([.region 1 .output (.transfer 2 12), .region 4 .input (.count 5) true] ++
      if s.name == "epoll_pwait2" then [rd 3 16 true] else [])
  | "epoll_ctl" => some [rd 3 12]
  | "select" | "_newselect" | "pselect6" | "pselect6_time64" =>
    if s.mode == .i386 && s.name == "select" then
      some [rd 0 20, .external "packed select pointers"]
    else
      some ([.region 1 .inout .fdset true, .region 2 .inout .fdset true,
        .region 3 .inout .fdset true, rw 4 (timespec s) true] ++
        if s.name.startsWith "pselect" then
          [.maskPair 5] else [])
  | "io_cancel" => some [rd 1 64, .ignored 2]
  | "io_setup" => some [rw 1 s.mode.pointerBytes]
  | "io_getevents" => some [.region 3 .output (.transfer 2 32), rd 4 (timespec s) true]
  | "io_pgetevents" | "io_pgetevents_time64" =>
    some [.region 3 .output (.transfer 2 32), rd 4 (timespec s) true,
      .maskPair 5]
  | "io_submit" => some [.region 2 .input (.count 1 s.mode.pointerBytes), .external "iocb commands"]
  | "io_uring_setup" => some [rw 1 120, .external "ring memory"]
  | _ => none

def time (s : Signature) : Option (List Rule) :=
  let t := timespec s
  let w := kernelWord s
  match s.name with
  | "time" => some [wr 0 w true]
  | "stime" => some [rd 0 w]
  | "times" => some [wr 0 (4*w) true]
  | "gettimeofday" => some [wr 0 (2*w) true, wr 1 8 true]
  | "settimeofday" => some [rd 0 (2*w) true, rd 1 8 true]
  | "getitimer" => some [wr 1 (4*w)]
  | "setitimer" => some [rd 1 (4*w) true, wr 2 (4*w) true]
  | "utime" => some [.path 0, rd 1 (2*w) true]
  | "utimes" => some [.path 0, rd 1 (4*w) true]
  | "futimesat" | "utimensat" | "utimensat_time64" => some [.path 1 true, rd 2 (2*t) true]
  | "clock_settime" | "clock_settime64" => some [rd 1 t]
  | "clock_gettime" | "clock_gettime64" | "sched_rr_get_interval"
  | "sched_rr_get_interval_time64" => some [wr 1 t]
  | "clock_getres" | "clock_getres_time64" => some [wr 1 t true]
  | "nanosleep" => some [rd 0 t, wr 1 t true]
  | "clock_nanosleep" | "clock_nanosleep_time64" => some [rd 2 t, wr 3 t true]
  | "timer_create" => some [rd 1 64 true, wr 2 4]
  | "timer_settime" | "timer_settime64" | "timerfd_settime" | "timerfd_settime64" =>
    some [rd 2 (2*t), wr 3 (2*t) true]
  | "timer_gettime" | "timer_gettime64" | "timerfd_gettime" | "timerfd_gettime64" =>
    some [wr 1 (2*t)]
  | "adjtimex" => some [rw 0 (if t == 8 then 128 else 208)]
  | "clock_adjtime" | "clock_adjtime64" => some [rw 1 (if t == 8 then 128 else 208)]
  | "mq_open" => some [.path 0, rd 3 (8*w) true]
  | "mq_getsetattr" => some [rd 1 (8*w) true, wr 2 (8*w) true]
  | "mq_timedsend" | "mq_timedsend_time64" =>
    some [.region 1 .input (.count 2), rd 4 t true]
  | "mq_timedreceive" | "mq_timedreceive_time64" =>
    some [.region 1 .output (.transfer 2), wr 3 4 true, rd 4 t true]
  | "semop" => some [.region 1 .input (.count 2 6)]
  | "semtimedop" | "semtimedop_time64" => some [.region 1 .input (.count 2 6), rd 3 t true]
  | "msgsnd" => some [.region 1 .input (.count 2 1 w)]
  | "msgrcv" => some [.msgCopy, .region 1 .output (.transfer 2 1 w)]
  | _ => none

def process (s : Signature) : Option (List Rule) :=
  let w := kernelWord s
  let id := if s.mode == .i386 && !s.name.endsWith "32" then 2 else 4
  let sigaction := if s.mode == .native then 32 else 20
  let stack := if s.mode == .native then 24 else 12
  let usage := if s.mode == .i386 then 72 else 144
  match s.name with
  | "getresgid" | "getresuid" | "getresgid32" | "getresuid32" =>
    some [wr 0 id, wr 1 id, wr 2 id]
  | "getgroups" | "getgroups32" => some [.region 1 .output (.transfer 0 id)]
  | "setgroups" | "setgroups32" => some [.region 1 .input (.count 0 id)]
  | "getrlimit" | "ugetrlimit" => some [wr 1 (2*w)]
  | "setrlimit" => some [rd 1 (2*w)]
  | "prlimit64" => some [rd 2 16 true, wr 3 16 true]
  | "getrusage" => some [wr 1 usage]
  | "waitpid" => some [wr 1 4 true]
  | "wait4" => some [wr 1 4 true, wr 3 usage true]
  | "waitid" => some [wr 2 128 true, wr 4 usage true]
  | "clone" => some [.clone, .external "parent, child and deferred stores"]
  | "capget" | "capset" => some [.capability (s.name == "capget")]
  | "clone3" => some [.region 0 .input (.count 1), .external "clone flags and nested pointers"]
  | "getcpu" => some [wr 0 4 true, wr 1 4 true, .ignored 2]
  | "uname" => some [wr 0 390]
  | "olduname" => some [wr 0 325]
  | "oldolduname" => some [wr 0 45]
  | "sysinfo" => some [wr 0 (if w == 8 then 112 else 64)]
  | "setdomainname" | "sethostname" => some [.region 0 .input (.count 1)]
  | "sched_setaffinity" => some [.region 2 .input .cpuMask]
  | "sched_getaffinity" => some [.region 2 .output (.transfer 1)]
  | "sched_setparam" => some [rd 1 4]
  | "sched_getparam" => some [wr 1 4]
  | "sched_setscheduler" => some [rd 2 4]
  | "sched_setattr" => some [.sized 1 .inout 0 48]
  | "perf_event_open" => some [.sized 0 .inout 4 64, .external "event configuration"]
  | "sched_getattr" => some [.region 1 .output (.count 2)]
  | "sigaction" => some [rd 1 16 true, wr 2 16 true]
  | "rt_sigaction" => some [rd 1 sigaction true, wr 2 sigaction true]
  | "sigaltstack" => some [rd 0 stack true, wr 1 stack true]
  | "sigpending" => some [wr 0 4]
  | "sigprocmask" => some [rd 1 4 true, wr 2 4 true]
  | "rt_sigpending" => some [.region 0 .output (.count 1)]
  | "rt_sigprocmask" => some [rd 1 8 true, wr 2 8 true]
  | "rt_sigsuspend" => some [rd 0 8]
  | "rt_sigqueueinfo" => some [rd 2 128]
  | "rt_tgsigqueueinfo" => some [rd 3 128]
  | "rt_sigtimedwait" | "rt_sigtimedwait_time64" =>
    some [rd 0 8, wr 1 128 true, rd 2 (timespec s) true]
  | "pidfd_send_signal" => some [rd 2 128 true]
  | "signalfd" | "signalfd4" => some [rd 1 8]
  | "set_thread_area" | "get_thread_area" => some [rw 0 16]
  | "get_robust_list" => some [wr 1 s.mode.pointerBytes, wr 2 s.mode.pointerBytes]
  | "set_tid_address" | "set_robust_list" => some [.external "registered for later access"]
  | "rseq" => some [.region 0 .inout (.count 1), .external "registered for later access"]
  | "signal" => some [.ignored 1]
  | "sigreturn" | "rt_sigreturn" => some [.external "saved signal frame on user stack"]
  | _ => none

def misc (s : Signature) : Option (List Rule) :=
  match s.name with
  | "mmap" => some [.mmap (s.mode == .i386)]
  | "mmap2" => some [.mmap false]
  | "map_shadow_stack" => some [.mmap false, .shadowToken]
  | "mprotect" | "pkey_mprotect" | "munmap" | "mlock" | "mlock2" | "munlock"
  | "set_mempolicy_home_node" | "msync" | "madvise" | "mseal" | "remap_file_pages" => some [.virtual]
  | "mremap" => some [.virtual, .external "mremap flags and destination"]
  | "brk" => some [.external "previous program break"]
  | "mincore" => some [.virtual, .region 2 .output (.pages 1)]
  | "process_madvise" =>
    some [.region 1 .input (.count 2 (2 * s.mode.pointerBytes)), .external "remote mappings"]
  | "move_pages" =>
    some [.region 2 .input (.count 1 s.mode.pointerBytes), .region 3 .input (.count 1 4) true,
      .region 4 .output (.count 1 4), .external "page migration"]
  | "cachestat" => some [rd 1 16, wr 2 40]
  | "init_module" => some [.region 0 .input (.count 1), .path 2]
  | "kexec_file_load" => some [.region 3 .input (.count 2)]
  | "request_key" => some [.path 0, .path 1, .path 2 true]
  | "add_key" => some [.path 0, .path 1 true, .region 2 .input (.count 3)]
  | "landlock_create_ruleset" => some [.region 0 .input (.count 1) true]
  | "mount" => some [.path 0 true, .path 1, .path 2 true, .external "filesystem-specific data"]
  | "bpf" => some [.region 1 .inout (.count 2), .external "command-specific nested pointers"]
  | "lsm_list_modules" => some [.socketOutput 0 1]
  | "lsm_get_self_attr" => some [.socketOutput 1 2, .external "LSM context selection"]
  | "lsm_set_self_attr" => some [.region 1 .input (.count 2), .external "LSM context"]
  | "listmount" => some [.sized 0 .input 0 0, .region 1 .output (.transfer 2 8)]
  | "statmount" => some [.sized 0 .input 0 0, .region 1 .output (.count 2)]
  | "mq_notify" => some [rd 1 64 true, .external "notification type"]
  | "futex_requeue" => some [rd 0 48, .external "nested futex addresses"]
  | "futex_wait" => some [rd 4 16 true, .command 3]
  | "futex_wake" => some [.command 3]
  | "futex_waitv" =>
    some [.region 0 .input (.count 1 24), rd 3 16 true, .external "nested futex addresses"]
  | "futex" | "futex_time64" => some [rw 0 4, .command 1]
  | "ioctl" | "fcntl" | "fcntl64" | "shmctl" | "msgctl" | "io_uring_register"
  | "fsconfig" | "quotactl_fd" | "landlock_add_rule" => some [.command 1]
  | "keyctl" | "ipc" | "prctl" | "arch_prctl" | "ptrace" | "modify_ldt" | "socketcall"
  | "syslog" | "sysfs" | "seccomp" | "quotactl" => some [.command 0]
  | "semctl" | "reboot" | "kcmp" => some [.command 2]
  | "io_uring_enter" => some [.command 3]
  | "restart_syscall" => some [.external "task restart block"]
  | "uprobe" | "uretprobe" => some [.external "trampoline and saved context"]
  | _ => none

/-- Affirmative list of calls with no direct user data object. In particular,
an integer-typed command operand is never assumed pointer-free by default. -/
def scalarOnly : List String :=
  ["alarm", "close", "close_range", "dup", "dup2", "dup3", "epoll_create", "epoll_create1",
   "eventfd", "eventfd2", "exit", "exit_group", "fadvise64", "fadvise64_64", "fallocate",
   "fanotify_init", "fchdir", "fchmod", "fchown", "fchown32", "fdatasync", "flock", "fork",
   "fsmount", "fsync", "ftruncate", "ftruncate64", "getegid", "getegid32", "geteuid",
   "geteuid32", "getgid", "getgid32", "getpgid", "getpgrp", "getpid", "getppid", "getpriority",
   "getsid", "gettid", "getuid", "getuid32", "inotify_init", "inotify_init1", "inotify_rm_watch",
   "io_destroy", "ioperm", "iopl", "ioprio_get", "ioprio_set", "kill", "landlock_restrict_self",
   "listen", "lseek", "membarrier", "memfd_secret", "msgget", "nice", "pause", "personality",
   "pidfd_getfd", "pidfd_open", "pkey_alloc", "pkey_free", "process_mrelease", "readahead",
   "sched_get_priority_max", "sched_get_priority_min", "sched_getscheduler", "sched_yield",
   "semget", "setfsgid", "setfsgid32", "setfsuid", "setfsuid32", "setgid", "setgid32", "setns",
   "setpgid", "setpriority", "setregid", "setregid32", "setresgid", "setresgid32", "setresuid",
   "setresuid32", "setreuid", "setreuid32", "setsid", "setuid", "setuid32", "sgetmask",
   "shmget", "shutdown", "sigsuspend", "socket", "ssetmask", "sync", "sync_file_range",
   "syncfs", "tee", "tgkill", "timer_delete", "timer_getoverrun", "timerfd_create", "tkill",
   "umask", "unshare", "userfaultfd", "vfork", "vhangup"]

end Rules

def Signature.rules (s : Signature) : List Rule :=
  if s.availability != .vector then []
  else
    let specific := Rules.files s <|> Rules.io s <|> Rules.time s <|> Rules.process s <|>
      Rules.misc s
    specific.getD (if Rules.scalarOnly.contains s.name then []
      else [.external (s.name ++ " command, layout or external state")])

/-- The evaluator always emits an obligation for each uncovered pointer. -/
def Signature.uncovered (s : Signature) (rules : List Rule) : List Slot :=
  (List.finRange 6).filter fun i =>
    (s.field i).wire.isPointer && !rules.any (·.covers i)

end Silmaril.X86.ABI.Linux
