# Linux pagemap records

Import `Silmaril.Formats.Linux.Pagemap.Entry` for the public API in
`Silmaril.Formats.Linux.Pagemap`. The codec takes and returns one `UInt64`
word. `Raw` stores a bounded 55-bit payload and all nine flag bits, including
reserved positions. Both round-trip theorems quantify over the entire input
type. `interpret` takes a caller-selected `Context` and returns either an
`Observation` or an `InterpretError`.

## Wire layout and references

The baseline is Linux v6.15, commit
`0ff41df1cb268fc69e703a08a57ee14ae967d0ca`. Bit numbering starts at the least
significant bit. The source cross-check covers `make_pme`,
`pte_to_pagemap_entry`, the PMD and hugetlb paths, and `pagemap_read`. The
current guide supplies the historical notes and documented large-allocation
and shared-memory semantics.
[Current kernel guide](https://www.kernel.org/doc/html/latest/admin-guide/mm/pagemap.html)
· [Pinned guide](https://github.com/torvalds/linux/blob/0ff41df1cb268fc69e703a08a57ee14ae967d0ca/Documentation/admin-guide/mm/pagemap.rst)
· [Pinned writer](https://github.com/torvalds/linux/blob/0ff41df1cb268fc69e703a08a57ee14ae967d0ca/fs/proc/task_mmu.c#L1629-L2005)

| Bits | Meaning in the v6.15 profile |
| --- | --- |
| 0–54 | PFN for a present entry, swap-format payload for a swap entry, or zero for a missing PTE. |
| 0–4, 5–54 | Swap-format type and offset. Special entries can use this format and some offsets encode a PFN. |
| 55 | Soft-dirty indication. The writer can set it from the PTE or the VMA's `VM_SOFTDIRTY` flag. |
| 56 | Exclusive-mapping indication. Interpretation depends on the mapcount path and configuration. |
| 57 | UFFD write-protection indication. The writer can also report it for a swap-format marker. |
| 58 | Guard marker. The v6.15 writer emits it alongside bit 62. |
| 59–60 | Reserved, emitted as zero by the pinned writer. |
| 61 | File page or shared-anonymous page, documented since 3.5. |
| 62 | Swap-format entry, including special entries such as migration and PTE markers. |
| 63 | Present entry. |

The pinned writer uses `MAX_SWAPFILES_SHIFT = 5` and masks the resulting
payload to 55 bits. A v6.15 guard marker uses `SWP_PTE_MARKER` and the guard
bit in the marker offset. The semantic classifier checks the guard/swap flag
relationship and retains the marker payload when disclosed. Classifying other
special swap types requires a kernel-specific table.
[Swap type definitions](https://github.com/torvalds/linux/blob/0ff41df1cb268fc69e703a08a57ee14ae967d0ca/include/linux/swap.h#L42-L117)
· [PTE marker definitions](https://github.com/torvalds/linux/blob/0ff41df1cb268fc69e703a08a57ee14ae967d0ca/include/linux/swapops.h#L400-L470)

SHA-256 of the pinned source files, as served by GitHub raw:

| File | SHA-256 |
| --- | --- |
| `fs/proc/task_mmu.c` | `3f765a7e986a5a72b749f5c3378077b4035f377fa22e70f53f98036941bb31bc` |
| `Documentation/admin-guide/mm/pagemap.rst` | `191a39b497816ad5404398f1d54056912afe082353e4b613faa2584af639f299` |

## Profiles and validation

- Use `.pageShift` for bits 55–60 read as the historical shift. The guide
  describes that layout before 3.11. From 3.11 through the transition, choose
  `.pageShift` before the producer switches mode and `.legacySoftDirty`
  afterward. The legacy semantic layout assumes the bit-61 meaning introduced
  in 3.5. The producer's mode must come from outside the record.
  [Historical notes](https://www.kernel.org/doc/html/latest/admin-guide/mm/pagemap.html#other-notes)
- Use `.disclose` for the legacy policy without the payload capability
  gate. Use `.restrictedOpen` for the documented 4.0–4.1 policy, where
  unprivileged opens fail with `-EPERM` and there is no observation. The
  guide dates unconditional flags, bit 56 and masking to 4.2. The upstream
  v4.2 tag still uses `PM_STATUS2(pm->v2, ...)` and rejects unprivileged opens.
  The v4.3 tag has unconditional flags and `show_pfn`. Choose `.exclusive`
  and `.maskPayload` for that newer source behavior.
  [Guide](https://www.kernel.org/doc/html/latest/admin-guide/mm/pagemap.html)
  · [v4.0](https://github.com/torvalds/linux/blob/39a8804455fb23f09157341d3ba7db6d7ae6ee76/fs/proc/task_mmu.c#L1326-L1335)
  · [v4.1](https://github.com/torvalds/linux/blob/b953c0d234bc72e8489d3bf51a276c5c4ec85345/fs/proc/task_mmu.c#L1326-L1335)
  · [v4.2](https://github.com/torvalds/linux/blob/64291f7db5bd8150a74ad2036f1037e6a0428df2/fs/proc/task_mmu.c)
  · [v4.3](https://github.com/torvalds/linux/blob/6a13feb9c82803e2b815eca72fa7a9f5561d7861/fs/proc/task_mmu.c)
- Use `.uffdWp` for the WP layout with no guard bit and `.guardWp` for
  v6.15. The guides date bit 57 to 5.13, while the upstream v5.13 tag lacks
  `PM_UFFD_WP` and v5.14 has it. For a producer that implements the current
  guide's UFFD tracking layout with the guard bit, use `.guardUffdTracking`.
  The tracking profile was cross-checked against v7.4-rc5, commit
  `fe6ff8d5d675c01793b9f051d16055dd4aa75244`. A set tracking bit means WP in a `VM_UFFD_WP` VMA and RWP in a
  `VM_UFFD_RWP` VMA. Supply the VMA mode when available. The model retains
  an unresolved tracking indication when the mode is unknown. A clear
  indication carries no inference about the VMA's registration.
  [Current guide](https://www.kernel.org/doc/html/latest/admin-guide/mm/pagemap.html)
  · [v5.13](https://github.com/torvalds/linux/blob/62fb9874f5da54fdb243003b386128037319b219/fs/proc/task_mmu.c#L1291-L1310)
  · [v5.14](https://github.com/torvalds/linux/blob/7d2a07b769330c34b4deabeed939325c77a7ec2f/fs/proc/task_mmu.c#L1288-L1309)
  · [v7.4-rc5 writer](https://github.com/torvalds/linux/blob/fe6ff8d5d675c01793b9f051d16055dd4aa75244/fs/proc/task_mmu.c#L1915-L1976)

In v6.15, `show_pfn` is the file credential's `CAP_SYS_ADMIN` check
against `init_user_ns`. Availability also assumes an otherwise successful
read. Both PFNs and swap-format payloads are gated by `show_pfn`. Masking
preserves the high bits, including present and swap, while setting the low
55 bits to zero. `PayloadObservation` distinguishes disclosed zero from
redacted zero. The classifier reports a nonzero payload under masking as
inconsistent. It also detects simultaneous present and swap, a recognized
guard without swap, and unexpected payload on a missing page. The raw codec
preserves all these combinations. `.notPresent` covers an unmapped address
and an empty PTE within a VMA. VMA membership needs a separate source.
[Pinned writer](https://github.com/torvalds/linux/blob/0ff41df1cb268fc69e703a08a57ee14ae967d0ca/fs/proc/task_mmu.c#L1675-L2005)

## Exclusive mapping

The mapping model is a snapshot relation on address-space IDs, virtual pages,
and frames. `TraditionalReport` equates a set bit to one global mapping of
the queried frame. `LargeAllocationReport` assumes a tracked present mapping
of a member of the allocation and a conservative maybe-shared indicator.
Every actual mapping of any member in another address space implies the
indicator is set. When bit 56 is set, `set_sound` establishes that all
mappings of every member belong to the querying address space. This
abstraction allows unmapped members of a partially mapped allocation, as
well as aliases in the current address space. The clear bit says the tracker
reports maybe-shared. The report can retain that result after remote mappings
disappear.

The v6.15 page-table path checks `folio_precise_page_mapcount(...) == 1`
under `CONFIG_PAGE_MAPCOUNT` and otherwise consults
`folio_maybe_mapped_shared`. The latter accounts for non-large folios,
`CONFIG_MM_ID` and folio tracking. The hugetlb path has a separate shared
PMD check. The proved contracts apply to tracked mappings under each model's
premises. These premises abstract the kernel's bookkeeping and do not
establish the result of each walker path. The fixtures exhibit same-process
aliasing, sharing through a different frame of the allocation, and a stale
maybe-shared report after that frame's remote mapping is removed.
[Guide](https://www.kernel.org/doc/html/latest/admin-guide/mm/pagemap.html)
· [v6.15 writer](https://github.com/torvalds/linux/blob/0ff41df1cb268fc69e703a08a57ee14ae967d0ca/fs/proc/task_mmu.c#L1667-L1928)
· [v6.15 folio predicate](https://github.com/torvalds/linux/blob/0ff41df1cb268fc69e703a08a57ee14ae967d0ca/include/linux/mm.h#L2283-L2307)

## Shared-memory observations

`SharedPage` separates the backing state from the local PTE. When a shared
PTE is cleared on zap or swap-out, `cleared_observe_eq` shows that the
entire modeled pagemap record depends only on the VMA soft-dirty contribution.
It can therefore coincide for an allocated page in swap and a never-allocated
page. The PTE-only soft-dirty bit cannot be recovered from that record. The
kernel may still know the swap location via the page cache.
[Shared-memory exceptions](https://www.kernel.org/doc/html/latest/admin-guide/mm/pagemap.html#exceptions-for-shared-memory)

`SupplementaryObservation.Accurate` assumes observations at the same stable
backing offset and an exact SEEK_DATA data/hole result. For shared anonymous
mappings this requires access to the backing file, for instance through
`/proc/<pid>/map_files/`, and a filesystem that reports data and holes with
the required precision. It also assumes mincore faithfully reports the
backing page's residency, including swap cache. Under these assumptions
SEEK_DATA distinguishes swapped backing from an unallocated hole. A positive
data result with a negative residency result establishes swapped backing
outside the swap cache in this model. A positive residency result is
consistent with a swap-cache hit and with resident backing.
[Shared-memory exceptions](https://www.kernel.org/doc/html/latest/admin-guide/mm/pagemap.html#exceptions-for-shared-memory)

## Checking

Run `lake build --wfail +Silmaril.Formats.Linux.Pagemap.Entry +Silmaril.Formats.Linux.Pagemap.EntryExamples`
with the repo's Lean toolchain. The fixtures use synthetic words and snapshots.
The model covers individual observations. It leaves byte order, file offsets,
the page-table join, live reads, and concurrent VM changes to other layers.
