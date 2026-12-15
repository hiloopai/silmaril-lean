# Resident Forth memory

[Engine layout](../Defs.lean) · [Forth project](../../../../../docs/projects/forth/README.md) ·
[Core memory instances](../../Core/Store.lean) · [Byte operations](../../Memory.lean)

The interpreter uses the first 16 bytes for its header. Each subsequent
16-byte record holds the opcode, immediate, data cell and return cell
at one slot index. All four lanes become accessible together.

## Capacity and addressing

[Pages](Pages.lean) imports only the engine definitions. `pagesFor n`
counts a header and **n slots**. `slot_fits` uses the zero-based index
`i`, so its count is `i.toNat + 1`. One 64 KiB page holds 4095 slots.
At 65536 pages, 268435455 slots fit. The last four-byte cell begins
at byte 4294967292. Its exclusive end is 2³² and must be checked
in natural numbers.

The [layout laws](Layout.lean) identify the unsigned i32 multiply
and add with the natural byte address for indices below `maxSlots`.
They also cover a left shift followed by a static offset. The
[shared location theorems](../Thms.lean) establish alignment and
disjointness. An unchecked slot index could wrap and alias the header.

## What the representation guarantees

Names are relative to `Silmaril.Wasm.Execution.ForthEngine.Memory`.
[Rep](Defs.lean) relates the actual `Core.MemInst` to an `Image`.
The memory has an i32 address type and 1 to 65536 whole pages.
Allocated cells agree exactly with little-endian loads. Unallocated
cells are zero in the image. Actual out-of-bounds loads and stores fail.
The relation imposes no invariant on the values of the header, logical
stack depths or the contents of unused **allocated** slots.

The [representation theorems](Thms.lean) include the following.

* `Rep.initial` covers zero initialization at any permitted page count.
* `Rep.store` constructs the new bytes. `Rep.stored` accepts a concrete
  successful store. Both give the point update `Image.put`. A write
  preserves size and every other location.
* `Rep.grow` shows that a successful Core growth keeps the same
  abstract image and adds exactly the requested number of pages.
  Alignment prevents a four-byte cell from straddling the old end.
* `Rep.grow_none_iff` characterizes violations of the address-space
  limit or the declared maximum. Passing these bounds does not promise
  allocation. The Core instruction also consults the growth policy.

These are memory laws. Program validity, private access by the engine
and the behavior of imported functions require separate proofs.

## Checks

[Examples](Examples.lean) cover the memory32 endpoint symbolically
and exercise a real two-page byte array, a preserved return cell,
a newly accessible zero cell, out-of-bounds access and a declared limit.
The executable checks import Core's proved `growImpl?` optimization.

```sh
N=Silmaril.Wasm.Execution.ForthEngine.Memory.Examples
lake build --wfail "+$N"
make check CHECK_TARGETS="+$N"
lake env leanchecker --fresh "$N"
```
