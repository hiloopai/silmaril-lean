# Where is a local at this PC?

Import [Location.Defs](../../../Silmaril/Dwarf/Location/Defs.lean) for executable
operations or [Location.Thms](../../../Silmaril/Dwarf/Location/Thms.lean) for
verification. Names below are in `Silmaril.Dwarf.Location`.

## What to check

1. Obtain the live local, object width in bits, bit pattern, scope and frame address
   from the compiler or source semantics. Supply a separate machine snapshot,
   including the PC, register file, byte memory and, if needed, CFA and entry registers.
2. Build an `Expected`. For allocation validation supply `layout`, an ordered list
   of places, widths and offsets. Equal values in different slots then fail.
   Without a layout only the reconstructed bit pattern is compared.
3. Use `verifyFrameLocal` for a frame description and one local. For PC-indexed
   claims construct a `Plan` with the target address size and two lists, one
   for frame bases and one for local locations. Use `Locations.single` for
   a fixed description. By `plan_check_iff`,
   `plan.check scope m base expected = .ok true` checks the target width,
   all applicable frame bases and all local copies. Both lists must cover the PC.
   `corresponds_iff` lifts this obligation to every state satisfying the client's
   live-state invariant. Proving the invariant and covering the intended states
   are separate compiler obligations.

`Locations.select` preserves all simultaneous bounded descriptions in list
order. Half-open intervals exclude their high endpoint. Only a gap permits a
default. An empty description in a bounded entry suppresses the default.
`mem_select_iff` proves membership against the declarative `Locations.Applies`.
`verifyAtPC_iff` requires an in-bounds PC in scope, at least one claim, and
agreement of **every** applicable copy. This is deliberately stronger than
finding one copy that works. To compare copies at different places, omit
`layout` or validate the copies individually with their respective layouts.

## Observations and proofs

* `Description.read` distinguishes memory, a register, an implicit or computed
  value, and an unavailable part. Empty expressions can describe optimized-out
  objects or pieces. `hole_unavailable` prevents whole-value reconstruction
  from a partial observation. Missing machine inputs are errors. A gap has
  no selected description. A recovered zero is `some 0`.
* `verify_iff` and `verifyFrameLocal_iff` characterize successful comparisons.
  A failed comparison gives `.ok false`. A frame mismatch stops before the
  local read. A missing byte, register, frame input or CFA propagates a fault
  when required. No operation infers access rights from metadata.
* `frameSlot_true` verifies a spill from independently established facts
  about the frame, offset, physical address and memory. `load_spec` relates
  every radix-256 digit of a successful read to the actual byte at that
  address. `eval_lt` bounds successful results by the indexed integer width.
* The [client](../../../Silmaril/Dwarf/Location/Tests.lean) checks a spill,
  overlapping copies, a wrong layout and frame, a missing byte, a partial
  object and signed conversion using kernel reduction.

## Profile and specification

[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.5–2.6, 2.17 and 3.3
cover expressions, location descriptions, address ranges and subprograms.
The [version 5 errata](https://dwarfstd.org/errata-dwarf5.html) belong to
the target, including the meaning of an empty piece as undefined.
[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) §§2.5–2.6 and 2.17
share generic integer expressions, simple/composite descriptions and
PC ranges. Explicit base types and entry values are version 5 features.
This increment operates on **resolved IR**. It proves properties of the
model and checkers. It does not certify conformance of any bytes or DIE.

The target is flat, little-endian, with low-order subregister pieces and
LSB-first bit offsets. It uses 1, 2, 4 or 8 address bytes. The client maps
DWARF register numbers to address-sized low bits. Unwinder and function-entry
inputs need their own justification. Frame expressions produce the base
directly. Register frame descriptions use the register contents. Recursive
frame dependencies fail. Expression arithmetic wraps at the address width.
Reads crossing its boundary fail. Objects contain 1–4096 bits.

`Expr ty` distinguishes the generic word from CU-relative signed and unsigned
integer types of 1, 2, 4 or 8 bytes. Binary operations take generic words.
Ordering comparisons use signed operands.
Conversion uses the source signedness and destination width. Reinterpretation
requires equal widths. Register locations are separate from stack values.
No floating-point, segmented or alternate address spaces, vendor extensions,
branches, calls, TLS, implicit pointers or general entry-state evaluator are
modeled. Scope, relocation, register conventions, type resolution and source
identity remain client inputs. These assumptions exclude a whole-program
compiler correctness claim.

The [Wasm adapter](../../../Silmaril/Wasm/Tools/Dwarf/Location/Thms.lean)
converts resolved addr2line ranges in both directions and preserves half-open
membership. It leaves the Wasm reader and its filtering policy unchanged.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Location.Tests +Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Location.Tests
lake env leanchecker --fresh Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env lean -DwarningAsError=true tests/dwarf/LocationAxioms.lean
lake env lean -DwarningAsError=true Silmaril/Dwarf/Location/Tests.lean
node tests/ssa/krishnaswami/check_docs.cjs
```
