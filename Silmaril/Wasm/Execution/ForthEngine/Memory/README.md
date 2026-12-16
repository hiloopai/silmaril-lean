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

## Core instructions and the emitted space check

The [instruction theorems](Instructions/Thms.lean) work with any
operand stack below the instruction and any continuation.
`Rep.read_forced` and `Rep.write_forced` use the effective byte
address, allowing a static offset. Failed bounds checks force a trap.
`size_forced` reads the page count. `grow_step_iff` and `grow_seq_iff`
account for every growth outcome permitted by the current store and
profile. Successful growth returns the old page count. Failure returns
the i32 bit pattern for −1 and leaves the store unchanged.

The [space check](../Room/Defs.lean) grows memory zero only if
`required i` exceeds the current page count. It evaluates the slot
expression again on that path, before changing memory. The
[inversion theorems](Room/Thms.lean) apply to its actual emitted
Core instructions for `i < maxSlots` in memory32 with at most 65536 pages.

* `emit_inv` removes the check from a finite execution to any endpoint
  that cannot step. The remaining execution starts in `Room.postStore`
  with the original operand stack and one extra i32. The flag is 0
  on grant and 1 on refusal. The continuation can trap, throw, return
  or branch.
* `NeedInv.of_forced` derives the [index hypothesis](Room/Defs.lean)
  from a forced evaluation for every operand prefix and continuation.
  A safe [step operand](../Step/Reflection/Operand/Thms.lean)
  supplies this proof via `term_forced`.
* Given a forward index evaluation as well, `emit_seq_iff` proves
  both directions. `emit_iff` describes isolated outcomes.
  [`Rep.postStore`](Room/Image.lean) gives an instance representing
  the same image at the original address after either outcome.

These results characterize finite outcomes. They do not prove termination
of arbitrary index expressions or continuations. Program validity, memory
privacy and the behavior of imported functions require separate proofs.

## Checks

[Examples](Examples.lean) cover the memory32 endpoint symbolically
and exercise a real two-page byte array, a preserved return cell,
a newly accessible zero cell, out-of-bounds access and a declared limit.
The executable checks import Core's proved `growImpl?` optimization.
[Space-check examples](Room/Examples.lean) prove both success and refusal
at slot 4095 under the same nondeterministic profile. They also cover
oracle refusal, a declared maximum and abrupt continuation endpoints.

```sh
N=Silmaril.Wasm.Execution.ForthEngine.Memory.Room.Examples
lake build --wfail "+$N"
make check CHECK_TARGETS="+$N"
lake env leanchecker --fresh "$N"
```
