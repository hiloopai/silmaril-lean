# Reading DWARF fields

Import [Wire.Defs](../../../Silmaril/Dwarf/Wire/Defs.lean) in a consumer
and [Wire.Thms](../../../Silmaril/Dwarf/Wire/Thms.lean) for proofs.
The namespace is `Silmaril.Dwarf.Wire`. The target is DWARF 4 and 5
§§7.2, 7.4 and 7.6. See the [coverage guide](README.md) for sources.

## Contract

Start at `Cursor.ofBytes` or use `resolve` on a section-tagged `Offset`.
Resolution requires an actual byte. The caller supplies a section table for
one object and handles decompression, relocations and object selection.
A cursor stores an absolute section position and an exclusive limit with
a proof that both are in bounds. A `Reader` returns either a value and
the next cursor or a structured error.

* `take_iff` describes both views of an exact split. `take_truncated_iff`
  detects a short slice. A zero-length slice can start at the end.
* `uint_iff` characterizes success by a partition, a value below
  `256 ^ n` and equality to independently extracted radix digits.
  `encode_decode` preserves every byte. `decode_encode` requires the
  integer to fit. Raw width zero reads zero. Both orders are supported.
* `offset` uses four or eight bytes according to format. `address`
  accepts flat widths of 1, 2, 4 or 8 bytes. `resolve_iff` proves which
  section and byte are selected. It cannot establish a DIE boundary.
* `initialLength` accepts a four-byte word below `0xfffffff0`, or
  `0xffffffff` followed by an eight-byte word. Other high words are
  reserved. `contribution` also requires the entire declared body.
  Zero length here has no section-specific meaning.
* `uleb` and `sleb` stop on the first byte below 128 and accept padding
  within ten bytes if the value fits unsigned or signed 64 bits. The
  tenth continuation byte exhausts the profile even at end of input.
  Earlier exhaustion of the cursor gives truncation.

General correctness of the length and LEB readers remains open in this
increment. The [client](../../../examples/dwarf/Wire.lean) checks examples
including overflow, signed extension, truncation and nested boundaries by
kernel reduction.

## Wasm

[The adapter](../../../Silmaril/Wasm/Tools/Dwarf/Wire/Thms.lean) checks
the ambient range and runs a Wire reader inside `DR`. Field errors keep
the original position. Success forwards the returned position, so use
readers that preserve the range. The legacy reader and its error strings
are unchanged. There is no equivalence claim for the two implementations.

## Check

From the repository root with the pinned toolchain:

```sh
lake build --wfail +Silmaril.Dwarf +Silmaril.Wasm.Tools.Dwarf.Wire.Thms
lake env lean -DwarningAsError=true examples/dwarf/Wire.lean
lake env lean -DwarningAsError=true tests/dwarf/Axioms.lean
lake env leanchecker --fresh Silmaril.Dwarf
lake env leanchecker --fresh Silmaril.Wasm.Tools.Dwarf.Wire.Thms
```
