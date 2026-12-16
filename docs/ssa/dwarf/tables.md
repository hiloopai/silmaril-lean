# Table layout

[Definitions](../../../Silmaril/Dwarf/Tables/Defs.lean) and
[theorems](../../../Silmaril/Dwarf/Tables/Thms.lean) use
`Silmaril.Dwarf.Tables`. See [DWARF 5 errata](errata.md) §§7.4 and 7.34.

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
lake build --wfail +Silmaril.Dwarf.Tables.Thms
lake env lean -DwarningAsError=true examples/dwarf/Tables.lean
lake env leanchecker --fresh Silmaril.Dwarf.Tables.Thms
```
