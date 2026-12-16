# Does this reference point to a location list?

Use [ByteLists.decode](../../../Silmaril/Dwarf/Location/ByteLists/Defs.lean)
for a **packed** sequence of lists. Import the usual [Location headers](location.md).
The result has the same type as `decodeLocations`, which checks the requested
offset against the payload bounds without scanning earlier lists.

1. Supply the CU context, a cursor, a `ListRef` and the optional initial
   CU address. For v4 use the start of the section at offset zero. For v5
   use the header of the selected contribution, with section-relative
   positions. See [contribution selection](tables.md).
2. `ByteLists.lookup` scans from the payload origin to the end of the
   referenced list. It returns the start, unresolved rows with bounded
   expression cursors, optional default and first cursor past the list.
   `ByteLists.resolveRows` resolves base changes and returns absolute
   intervals with the original expression blocks.
3. `ByteLists.decode` combines both steps with `readDescription` for
   every expression in the referenced list. It retains all nonempty
   intervals and the optional default. Unsupported expressions in
   earlier lists do not require interpretation.
4. Supply the resulting `Locations` to `verifyAtPC`, or use two lists
   as `Plan.mk ctx.size frames locals`. Supply the live machine state,
   scope, expected frame and local value independently. The optional
   expected layout checks allocation. No metadata grants access to memory.

For active locations containing branches or stack copies, use
[Pieces.readList and checkAtPC](location-pieces.md). They use the same
checked boundaries and address equations.

For v5 offset arrays or an independent inventory of starts with gaps,
see [checked range and location lookup](location-ranges.md). It also
proves the shared v5 header grammar.

## Guarantees

The [entry grammar](../../../Silmaril/Dwarf/Location/ByteLists/Entries/Defs.lean)
uses Wire digit and partition relations. The
[list grammar](../../../Silmaril/Dwarf/Location/ByteLists/Grammar/Defs.lean)
requires a terminator and permits a single default immediately before it.
Neither grammar calls a reader. A boundary follows zero or more complete
lists. A reference also requires a complete list at that boundary.

The [public theorems](../../../Silmaril/Dwarf/Location/ByteLists/Thms.lean)
cover the following steps.

* `record_iff`, `readList_iff` and `locate_iff` give both directions.
  The remaining byte count suffices for each scan. `no_interior` excludes
  every strict interior position, including a terminator, an operand or
  expression bytes that happen to parse as another list.
* `lookup_spec` connects the boundary to the direct offset or the exact
  digits of the indexed slot, relative to the offset array.
* `rows_iff` relates absolute spans to independent endpoint equations
  and the current base. `decode_spec` connects the resulting descriptions
  to successful reads of the specified blocks. Equal endpoints cover no PCs.
* [`ByteLists.plan_verified`](../../../Silmaril/Dwarf/Location/Thms.lean)
  combines two such decodes and a successful plan check. It gives byte
  provenance for both claims and agreement with the independent expectations
  for every applicable copy at this PC. Decoding alone establishes no truth.

## Profile and limits

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) §§2.6.2 and 7.7.3
cover address pairs, base selection, the zero pair and two-byte block
lengths. [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.6.2, 7.7.3
and 7.29 cover LLE codes 0–8, counted expressions and list tables.
See the [errata review](errata.md) for corrections concerning the
expression payload, including unavailable pieces.

This profile uses little-endian flat 1/2/4/8-byte addresses and v5
DWARF32/64 offsets. Unsigned LEB operands are at most ten bytes and
64 bits. Scanning assumes the same address width throughout the prefix,
with no padding, interleaved GNU view records or shared list tails.
Use external size limits for untrusted sections. The scan repeats per
reference and does not validate the suffix. Bytes of another format
can accidentally satisfy the packed grammar. The caller establishes
the section identity, contribution origin, CU association, relocations
and address/type resolvers. The v5 header premise uses the existing
`readTable`. The proofs do not independently specify header bytes,
expression opcodes or range lists. Missing inputs, unsupported tags,
bad references and truncation are errors. A valid empty list has no
applicable location.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Location.SectionTests +Silmaril.Dwarf.Location.Tests +Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Location.SectionTests
lake env lean -DwarningAsError=true tests/dwarf/LocationAxioms.lean
lake env python3 -B tests/dwarf/location_compilers.py
```

The [Lean cases](../../../Silmaril/Dwarf/Location/SectionTests.lean)
cover both offset widths, all tags, defaults, malformed inputs and
interior offsets. The [Linux x86-64 client](../../../tests/dwarf/location_compilers.py)
compares linked GCC and Clang lists with readelf, symbol extents and
register snapshots from stripped binaries. Both versions run with each
reader. For the packed GCC cases an empty register constraint keeps the
local in a list with GNU views disabled. The [client](../../../tests/dwarf/LocationCompiler.lean)
also rejects every interior offset of each selected packed list and a
changed expected value. These finite tests assume the external tools.
