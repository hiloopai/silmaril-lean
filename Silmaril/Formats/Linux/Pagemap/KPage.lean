module

public import Silmaril.Formats.Linux.Pagemap.KPage.Thms

/-!
# Linux PFN-indexed proc records

`KPageFlags`, `KPageCount` and `KPageCgroup` are the records for `/proc/kpageflags`,
`/proc/kpagecount` and `/proc/kpagecgroup`. The Linux ABI spells the last path `kpagecgroup`.
Each array stores one native-endian 64-bit word per page frame number (PFN). These codecs
operate on the `UInt64` words after byte-order handling. The PFN is the position in the array.

The stable flag positions and portable semantics come from the
[Linux pagemap guide](https://www.kernel.org/doc/html/latest/admin-guide/mm/pagemap.html) and
the [UAPI flag header](https://github.com/torvalds/linux/blob/19cc08c1a6a650f8e54c0461ff198be6448f425d/include/uapi/linux/kernel-page-flags.h).
Implementation-specific behavior is scoped to Linux commit
`19cc08c1a6a650f8e54c0461ff198be6448f425d` (2026-11-30).

* All three arrays are built with `CONFIG_PROC_PAGE_MONITOR`. The cgroup file additionally
  requires `CONFIG_MEMCG`. The proc read loop can emit zero for a PFN without an online page,
  including for the flags array. The flag helper itself has a `NOPAGE` case for a null page.
  Keep file or record unavailability outside the word codec. A decoded zero word is an
  available observation and does not by itself establish the state of the PFN.
  [Proc build](https://github.com/torvalds/linux/blob/19cc08c1a6a650f8e54c0461ff198be6448f425d/fs/proc/Makefile),
  [proc reader and flag projection](https://github.com/torvalds/linux/blob/19cc08c1a6a650f8e54c0461ff198be6448f425d/fs/proc/page.c).
* Flag reads can report folio-wide information. Compound allocations have a head followed by
  tails, and the pinned implementation projects compound position and many flags from a
  snapshot of the containing folio. It also checks non-head buddy pages for membership in a
  free block. `IDLE` requires idle-page flag support (`CONFIG_PAGE_IDLE_FLAG`, selected by
  `CONFIG_IDLE_PAGE_TRACKING`) and can lag PTE accesses. The UAPI header dates the addition
  of bits 11–20 to Linux 2.6.31. Bits 27–63 include unassigned
  positions and unstable kernel-internal flags. `KPageFlags` preserves them without assuming
  their meaning or imposing exclusions on named flag combinations.
  [Snapshot code](https://github.com/torvalds/linux/blob/19cc08c1a6a650f8e54c0461ff198be6448f425d/mm/util.c),
  [VM configuration](https://github.com/torvalds/linux/blob/19cc08c1a6a650f8e54c0461ff198be6448f425d/mm/Kconfig),
  [internal flag header](https://github.com/torvalds/linux/blob/19cc08c1a6a650f8e54c0461ff198be6448f425d/include/linux/kernel-page-flags.h).
* The guide distinguishes exact per-page counts from a shared average on configurations
  that omit per-page counts for large allocations. The average is at least one whenever a
  constituent is mapped. The pinned code selects the exact path with `CONFIG_PAGE_MAPCOUNT`.
  With that option disabled, the large-folio branch is modeled by
  `KPageCount.LargeFolioMapcounts.reportedAverage` for coherent reverse-map counts that fit
  the kernel arithmetic. Its rounding rule is specific to this source. Kernel count
  semantics cover tracked user mappings, so a mapped shared zero page can report zero.
  [Mapcount helpers](https://github.com/torvalds/linux/blob/19cc08c1a6a650f8e54c0461ff198be6448f425d/fs/proc/internal.h).
* For an online page with a memory cgroup charge, the pinned kernel attempts to report the
  inode of the closest online ancestor of the charged cgroup, including the cgroup itself.
  An available zero word can represent no reported charge. Inodes are an observation at
  read time and can be reused.
  [Memory cgroup inode lookup](https://github.com/torvalds/linux/blob/19cc08c1a6a650f8e54c0461ff198be6448f425d/mm/memcontrol.c).

Build the API and examples with
`lake build --wfail +Silmaril.Formats.Linux.Pagemap.KPage +Silmaril.Formats.Linux.Pagemap.KPage.Examples`.
-/
