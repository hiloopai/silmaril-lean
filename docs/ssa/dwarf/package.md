# Selecting package contributions

[Definitions](../../../Silmaril/Dwarf/Package/Defs.lean) and
[theorems](../../../Silmaril/Dwarf/Package/Thms.lean) use
`Silmaril.Dwarf.Package`. The target is [DWARF 5](README.md)
§7.3.5.1–3, package files and their compilation and type unit indexes.

## Profile

Choose one `.debug_cu_index` or `.debug_tu_index` and run
`(readIndex endian).run (.ofBytes data)`. The reader checks version 5
and the exact matrix dimensions. It re-probes occupied slots and
checks the one-based row assignments. It accepts the empty header
or a power-of-two slot table with load below two thirds
and distinct known section identifiers. A zero signature with a nonzero row is occupied. Cells of size and offset zero
are absent. Matrix positions and sizes are 32-bit quantities. Signature
values are unsigned 64-bit quantities in the supplied byte order.

Provide a section table for the **same package**, keyed by logical
section kind. The raw section names carry a `.dwo` suffix.
`select sections entries signature kind` returns a bounded view in
package coordinates. A missing cell returns `ok none`. Duplicate
cells, missing backing sections and out-of-bounds contributions fail.
Only the selected cell's extent is checked.

## What is proved

* `probe_iff` compares double hashing with a bounded derivation that
  skips occupied slots of other signatures. `probe_sound` guarantees
  that a returned row is nonzero and actually in the table.
* `candidates_iff`, `absent_iff` and `select_iff` specify the key,
  unique cell, underlying bytes and both endpoints exactly.
* `matchesBytes_iff` requires the selected contribution to agree
  with independently supplied bytes. Use this when packaging preserves
  a section byte for byte. Rewritten string offsets need a different
  comparison.

The matrix parser, global table validity and coverage by a full probe
cycle remain unproved. The reader does not validate required column
combinations, overlap rules, CU/TU contents, skeleton
links, signature computation or offsets inside a contribution.
DWARF 4 GNU split/package formats, version 2 indexes, offsets above
32 bits and supplementary files are outside this profile.

## Check

```sh
lake build --wfail +Silmaril.Dwarf.Package.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Package.Thms
lake env bash tests/dwarf/package.sh
```

The [client](../../../examples/dwarf/Package.lean) compares compile and type
units' info and abbreviations with their original split objects.
It tests two-unit CU packages from GCC and Clang and a split C++ type
unit from G++ on little-endian ELF. The test also uses GNU objcopy
and llvm-dwp. Set `CLANG` and `DWP` to select the binaries.
The TU fixture expects the first G++ info section to hold the type unit.
Other columns have no byte comparison here.
