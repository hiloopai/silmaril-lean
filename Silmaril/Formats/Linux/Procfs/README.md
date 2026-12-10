# Typed `/proc/PID` Table 1-1 slice

This slice follows Linux `Documentation/filesystems/proc.rst` Table 1-1 at
Linux commit [`292ac9b693fa0ccb541abb54c60a8507507ce364`](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/Documentation/filesystems/proc.rst?id=292ac9b693fa0ccb541abb54c60a8507507ce364),
the source revision corresponding to the checked documentation snapshot. The
rendered documentation is [the proc filesystem guide](https://docs.kernel.org/filesystems/proc.html).
The table has 19 rows and `table11` preserves their order and spelling.

| row | documented spelling | enum | typed AST | documented shape and coverage |
|---:|---|---|---|---|
| 1 | `clear_refs` | `clearRefs` | `ClearRefsAst` | optional write command, raw bytes retained |
| 2 | `cmdline` | `cmdline` | `CmdlineAst` | NUL-separated arguments plus raw bytes |
| 3 | `cpu` | `cpu` | `CpuAst` | legacy `(2.4)(smp)` documentation row, optional current/last CPU fields plus raw bytes |
| 4 | `cwd` | `cwd` | `CwdAst` | symbolic-link target bytes |
| 5 | `environ` | `environ` | `EnvironAst` | NUL-separated binding spans plus raw bytes |
| 6 | `exe` | `exe` | `ExeAst` | symbolic-link target bytes |
| 7 | `fd` | `fd` | `FdAst` | directory child numbers when numeric, plus raw link bytes |
| 8 | `maps` | `maps` | `MapsAst` | optional range/access/offset/inode fields with raw tails |
| 9 | `mem` | `mem` | `MemAst` | offset and byte span, preserving arbitrary bytes |
| 10 | `root` | `root` | `RootAst` | symbolic-link target bytes |
| 11 | `stat` | `stat` | `StatAst` | ordered fields and raw bytes |
| 12 | `statm` | `statm` | `StatmAst` | seven labeled page-count options and raw bytes |
| 13 | `status` | `status` | `StatusAst` | key/value lines and raw bytes |
| 14 | `wchan` | `wchan` | `WchanAst` | symbol/zero text and raw bytes, CONFIG_KALLSYMS-dependent |
| 15 | `pagemap` | `pagemap` | `PagemapAst` | typed capture and parsed result using existing pagemap APIs |
| 16 | `stack` | `stack` | `StackAst` | stack-trace lines and raw bytes, CONFIG_STACKTRACE-dependent |
| 17 | `smaps` | `smaps` | `SmapsAst` | mapping range/access fields with raw tails |
| 18 | `smaps_rollup` | `smapsRollup` | `SmapsRollupAst` | ordered fields and raw bytes |
| 19 | `numa_maps` | `numaMaps` | `NumaMapsAst` | one opaque mapping line per record, raw bytes |

The documentation's literal `smaps_rollup` spelling is the kernel ABI spelling. The `name` and `ofName` functions preserve documented spellings. The legacy `cpu` row is therefore documented coverage, not an unconditional claim that current kernels expose a `cpu` entry.
The `cpu` row is retained because C1 covers the table exactly. In the cited
current `fs/proc/base.c` source, the task directory registration contains
`cmdline`, `statm`, `maps`, `mem`, `wchan`, and the other rows but no standalone
`cpu` registration. The table marks it as a 2.4 SMP-era entry, so this model
records it as a documented legacy shape and does not claim current kernels expose
it.
The model does not silently normalize it. `cwd`, `exe`, and `root` are links,
`fd` is a directory, and all four are represented by dedicated shapes. Kernel
configuration, permissions, process state, and kernel version can make an entry
absent or unreadable. `Availability.absent` and `.unavailable` are distinct from
`.present` with an empty byte list.

The AST intentionally does not claim to parse every field. Raw bytes remain
available for newline and NUL boundaries, escaped paths, arbitrary names,
concurrent changes, and file offsets. The pagemap row is the one structured bridge
in this slice. Its `PageTableCapture` and `PageTableState` preserve unavailable,
uncaptured, out-of-window, masked, and observed-zero cases from
`Silmaril.Formats.Linux.Pagemap`.


## Root PFN-array slice

`ProcPath` distinguishes `/proc`, `/proc/kpageflags`, `/proc/kpagecount`,
`/proc/kpagecgroup`, `/proc/PID`, and `/proc/PID/<entry>`. `RootKind` and
`RootCapture` cover the three existing typed PFN-array formats through their
`ProcFile`, `WordLayout`, and typed lookup APIs. `RootCapture` stores the capture and byte order, while `RootCapture.layout` computes the layout from them. This is a small root model and
does not attempt a general proc root directory grammar.

`PagemapAst.ofCapture` checks the `/proc/PID` binding against
`PageTableCapture.metadata.pid`. It stores only the capture and computes the
parsed state through `PagemapAst.parsed`, so the AST cannot contain divergent
capture and parsed states.

The later proc documentation describes `pagemap`'s PFN relationship to
`/proc/kpageflags` and `/proc/kpagecount`, and the source implementation is
[`fs/proc/task_mmu.c`](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/fs/proc/task_mmu.c?id=292ac9b693fa0ccb541abb54c60a8507507ce364).
This deliverable does not model proc I/O, access checks, snapshot consistency, or
all root-level proc endpoints.
