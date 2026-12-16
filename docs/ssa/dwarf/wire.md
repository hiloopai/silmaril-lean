# Reading and writing DWARF fields

Import [Wire.Defs](../../../Silmaril/Dwarf/Wire/Defs.lean) in a consumer
and [Wire.Thms](../../../Silmaril/Dwarf/Wire/Thms.lean) for proofs.
The namespace is `Silmaril.Dwarf.Wire`. The target is DWARF 4 and 5
§§7.2, 7.4 and 7.6. See the [coverage guide](README.md) for sources.

## Contract

Start at `Cursor.ofBytes` or use `resolve` on a section-tagged `Offset`.
Resolution requires an actual byte. The caller supplies a section table for
one object and handles decompression, relocations and object selection.
For split units use the [version 5 package index](package.md) to select
a bounded contribution in package coordinates.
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

## Proofs and limits

`zbytes_iff` characterizes a byte string with no interior zero followed
by a zero terminator. `Parser` and `field` compose readers while keeping
field failures, malformed records and unsupported features distinct.

`bytes_slice` identifies the materialized bytes with an exact sublist.
`section_iff` proves that `ofName?` recognizes exactly the ordinary
section spellings. Unknown names and aliases give `none`.
`address_iff`, `offset_iff`, `initialLength_iff` and `contribution_iff`
characterize success by digit encodings, format constraints and exact
splits. `length_span` relates the consumed width to the format.
`uint_roundtrip`, `length_roundtrip` and `contribution_roundtrip` recover
an encoded prefix and preserve the arbitrary trailing bytes. These raw encoders
keep only the low digits. Require the value or length bound in the theorem
before writing a field.

`readLeb_iff` compares the scanner with a nonempty sequence of seven-bit
digits whose independently spelled bytes occur at successive positions.
`signed_value` proves that the signed recurrence subtracts 128 to the
power of the digit count exactly when the sign bit is set. `uleb_iff`
and `sleb_iff` add the bounds of the profile. `uleb_roundtrip` and
`sleb_roundtrip` read the output of `unsignedDigits 9` and `signedDigits 9`
on every representable input, before any suffix. Different padded
spellings may decode to the same number.

The [client](../../../examples/dwarf/Wire.lean) checks examples
including overflow, signed extension, truncation and nested boundaries by
kernel reduction.

## Checked writers

Use [Writer.Defs](../../../Silmaril/Dwarf/Wire/Writer/Defs.lean) in a
producer and [Writer.Thms](../../../Silmaril/Dwarf/Wire/Writer/Thms.lean)
for proofs. Call `Writer.uint`, `address`, `offset`, `initialLength`,
`uleb`, `sleb`, `zbytes` or `contribution` in the `Wire.Writer` namespace.
Each returns bytes or an error. The writers apply the reader widths
above, check the implied section of an offset and reject interior zero
bytes. A reserved DWARF32 length gives `.overflow`. A contribution
takes its length from the payload.

The `*_ok` equivalences give the exact input domains. Each field's
`*_back` theorem proves `ReadsBack` on success. At any position whose
remaining slice begins with the written bytes, the matching reader
recovers the value, advances by exactly that many bytes, keeps the
same backing array and limit, and leaves the suffix untouched.
`contribution_back` also recovers the payload bytes as a bounded view.
The [client](../../../examples/dwarf/Wire.lean) composes two such proofs.

These contracts allow the caller to choose the wrong form, target
object or payload. The writer cannot check references, rules for
individual tables, text encoding or the truth of debug information.
Rewriting a padded LEB may change its bytes.

### Validate compact LEB128 output

For the producer convention of §7.6 use `Writer.checkUleb.run cursor`
or `Writer.checkSleb.run cursor`. These parsers preserve field errors
and reject redundant high digits. For example, `c0 00` is minimal
for signed 64. An unsigned 64 needs only `40`. A padded value that
the ordinary reader accepts can therefore fail the producer check.

`unsigned_shortest` and `signed_shortest` minimize the digit count
over **all** nonempty spellings of the same representable value.
`checkUleb_iff` and `checkSleb_iff` characterize success by the exact
byte relation, value range and this independent minimum. Both
`*_back` theorems also prove that the corresponding checked writer's
output passes this stricter parser, preserving any suffix. The
64-bit limit and ten-byte scan bound remain library choices.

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

On little-endian ELF, run `lake env bash tests/dwarf/contributions.sh`
with GCC, Clang and objcopy. Set `CLANG` to select an alternate Clang.
The [file client](../../../examples/dwarf/Contribution.lean) checks the
boundary, version and format of one linked compilation unit in all
eight compiler/version/format combinations. It does not inspect DIEs.
