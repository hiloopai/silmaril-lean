# Table layout

[Definitions](../../../Silmaril/Dwarf/Tables/Defs.lean) and
[theorems](../../../Silmaril/Dwarf/Tables/Thms.lean) use
`Silmaril.Dwarf.Tables`. See [DWARF 5 errata](errata.md) §§7.4 and 7.34.

## Find a contribution from a reference

Use `locate endian sections target offset unitFormat` when a
format-dependent reference identifies a byte in a length-prefixed
section of one object. Choose `.start` for an offset to the initial
length itself, or `.body` for an offset after the length field, such
as a v5 address-array base. Neither accepts a pointer into the length
field or a one-past-end body reference. The result is a `Block`.
Pass `block.whole` to a consumer expecting the initial length, or
`block.body` to one expecting the next byte. Both views end at the
same exclusive limit, with positions in the original section.

`lengthPrefixed` admits info, types, line, addr, str_offsets, loclists,
rnglists, frame, aranges, pubnames, pubtypes and names. In particular,
v4 loc/ranges, abbreviation and macro streams have different framing.
Choose the version and object before calling. A missing section,
unsupported framing, malformed length, absent target and mismatched
format give separate errors. A bad suffix invalidates the whole scan.
Unrelated contributions can use a different format.

For several lookups or a bounded package slice, call `scan endian cursor`
once and reuse the list with `select blocks target absoluteOffset unitFormat`.
The scan walks the length fields in order without copying bodies.
Selection searches the list linearly and rejects duplicates.
Only use this interface where the reference requires matching formats.

* `scan_iff` characterizes the entire inventory by the independent
  `Blocks` grammar of length fields and exact splits, in both directions.
  Even a zero-byte body advances past its length. The byte-count bound
  on iteration excludes no derivation.
* `Blocks.tiling`, `source` and `reread` give adjacency, backing bytes,
  bounds and an exact second read of every bounded whole contribution.
  `Blocks.unique` excludes ambiguous matches in a scanned inventory.
* `locate_iff` requires the requested section, a complete grammar
  derivation, a matching start or interior byte and the unit's format.
  `select_iff` also applies to manually supplied inventories, for
  which no relation to the input section is assumed.

A body can include more header fields. These checks cannot distinguish
a zero length from four zero padding bytes, prove that a reference names
an actual entry or validate a table's version. Use the topic reader
to check those constraints. For example,
[the address-table client](../../../examples/dwarf/AddressTables.lean)
reads the base and indexed low PC from each CU.
`Location.readAddresses` checks the base against the selected array's
actual start before looking up the address.

## Check supplied extents

Supply the extents of **whole** tables, including their headers,
in section order. For a length-prefixed table use the input position
and the position returned by `Wire.contribution`. Include any padding
internal to a table. `contiguous size tables` checks an exact partition
of the supplied section. This profile also rejects trailing padding
and empty extents. An empty section accepts the empty list.

`contiguous_iff` characterizes success by an inductive tiling.
`coverage` proves that every byte in the section belongs to exactly one
listed extent and that no extent covers any byte outside the section.
`consistent_iff` checks that the supplied formats all have the unit's
offset width. Pass only the tables that must agree for that unit.
Address size is independent. Neither checker discovers boundaries,
validates table contents or identifies which references belong to a unit.

```sh
lake build --wfail +Silmaril.Dwarf.Tables.Thms +Silmaril.Dwarf.Location.Defs +Silmaril.Dwarf.Info.Defs
lake env lean -DwarningAsError=true examples/dwarf/Tables.lean
lake env leanchecker --fresh Silmaril.Dwarf.Tables.Thms
```

On little-endian x86-64 ELF, run `lake env bash tests/dwarf/tables.sh`
with Clang (or set `CLANG`), GCC and GNU binutils. The
[fixture](../../../tests/dwarf/tables.sh) links two single-function
v5 CUs at each of `-O0` and `-O2`, with either matching or mixed
DWARF32/64 formats. It compares the CU PCs in link order with
symbol addresses from `nm`. The
[kernel examples](../../../examples/dwarf/Tables.lean) include
big-endian lengths, payload and header bounds, ambiguity, malformed
suffixes and a proof of unique section coverage.
