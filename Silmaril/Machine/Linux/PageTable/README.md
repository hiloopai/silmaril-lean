# Linux page-table mappings

Import `Silmaril.Machine.Linux.PageTable.Thms`. The model describes the
present mappings of a single address space. Supply a `Geometry` with exclusive
virtual and physical byte-address limits and the page shifts supported by
the model. Shift `h` means `2^h` bytes, matching Prelude's page-family index.
The worked x86-64-style profile models the lower virtual half with 4 KiB
(shift 12), 2 MiB (21), and 1 GiB (30) pages. The profile assumes those
sizes are enabled. [Linux page tables, v6.18](https://docs.kernel.org/6.18/mm/page_tables.html)

A `Mapping g h` requires virtual and physical bases aligned to `2^h` and
both half-open intervals to fit their limits. A `Table` is a finite list
with pairwise disjoint virtual intervals, including across page sizes.
`lookup` scans the list for the covering mapping and returns a `Fin (2^h)`
offset. `translate` adds that offset to the physical frame base.

- `Table.lookup_eq_some_iff` characterizes hits by membership and the
  virtual address equation. `Table.matches_unique` derives uniqueness from
  virtual disjointness. `Table.lookup_eq_none_iff` characterizes gaps.
- `Hit.ranges` bounds both addresses. `Hit.offset_preserved` gives the same
  page-relative byte offset on both sides. `Table.translate_eq_some_iff`
  relates the resulting physical address to the matching entry.
- `Memory P`, for `P : Nat → Type u`, supplies a payload of type `P h` at a
  typed physical frame. `resolve` returns the hit and its backing payload.
  `readByte` applies a bounded reader to that payload and offset. A missing
  frame yields `none` even when translation succeeds. Theorems
  `Table.resolve_eq_some_iff` and `Table.readByte_eq_some_iff` specify the
  successful cases. `Table.readByte_eq_none_iff` specifies failed reads.
- Same-size aliases to the same physical base share one storage key. Stores
  can also supply overlapping frames at different sizes. For such stores,
  `Memory.ByteCoherent` expresses agreement at each physical byte. Under
  this condition, `Memory.readByte_eq_of_alias` proves that any two successful
  reads translating to the same physical byte agree, across address spaces
  and page sizes.

The core takes a reader of type `∀ h, P h → Fin (2 ^ h) → UInt8`. A
`PageFamily P` instance supplies that reader directly through `PageLike.get`.
The contiguous byte representation can stay with the caller, for example
`Machine.Page.Page.readFin` for compressed pages. `FamilyTree` groups
contiguous payload bytes, and `SparseTree` indexes uniform leaf positions.
The mapping list records one interval and its page size per entry.

The model takes its mappings and backing frames as inputs. Its address
geometry models a contiguous interval. Page-table hardware encodings,
permissions, and fault handling are outside its scope. The proc ABI's
`PageTableState` represents observations such as captured records and
disclosed PFNs, with a separate input and validity contract.
[Linux proc pagemap observations](../../../Formats/Linux/Pagemap/README.md)

The [worked examples](Examples.lean) cover 4 KiB and 2 MiB pages, mixed-size
physical aliasing, virtual non-overlap, gaps, and missing backing. Build the
public statements, proofs, and fixtures with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Machine.Linux.PageTable.Examples
```
