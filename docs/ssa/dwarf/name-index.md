# Reading DWARF name indexes

Use [Index.Defs](../../../Silmaril/Dwarf/Names/Index/Defs.lean) for
execution and [Index.Thms](../../../Silmaril/Dwarf/Names/Index/Thms.lean)
for proofs. The namespace is `Silmaril.Dwarf.Names.Index`.
The [older projection](names.md) remains available.

## One contribution

* For DWARF 4 `.debug_pubnames` or `.debug_pubtypes`, run
  `(readPublic endian).run cursor`. The version 2 set retains
  the CU position and claimed size as well as each name and DIE offset.
* For DWARF 5 `.debug_names`, run `(read endian strings).run cursor`
  with the relocated string pool for the selected object.
  The result is a table and the cursor at the next contribution.
  A failure releases no partial table.
* Use `table.lookup name` for all entries of that exact byte spelling,
  including different units. Inspect `entry.owner` before using the
  unit-relative `entry.die`. Local CUs and TUs use section offsets.
  Foreign TUs use signatures and an optional CU offset as a locator.
  A TU index addresses local units first and continues into the foreign
  array. Only a single CU supplies an implicit CU index.

The table stores the absolute `poolOrigin`. Entry positions, exclusive
ends and parent offsets are relative to that origin, including zero.
Parents may name an entry other than the first in a series.
The reader follows numeric parents to discover nameless entries, including
forward references. Unknown abbreviation codes, overlaps between occupied
regions and pointers to terminators fail. Each named region includes its
terminator. Gaps and abbreviation padding are opaque. Parent *ancestry*,
cycles, type hashes and the truth of indexed names need separate checks.

## Byte contract

`readPublic_iff` and `read_iff` characterize success in both directions.
`Encodes.span` gives progress, bounds and preservation of the section and
outer limit. The two interpretations of the
[field grammar](../../../Silmaril/Dwarf/Names/Index/Grammar.lean)
share field order, permitted forms and pure conversions.
The relation uses digit equations, exact byte spans and an inductive
terminated series. It invokes no byte readers. The series parser's
iteration limit loses no derivation. Nameless discovery is bounded by
the pool size in both interpretations.

`Table.Valid` requires disjoint series and nameless spans, unique entry
positions, known numeric parent positions and a consistent hash table.
When hashing is present, each bucket identifies the first of a contiguous
run of one-based positions, or zero for an empty bucket. Bucket groups
need not be in numeric order. `Table.lookup_iff` gives exact membership
including collisions. Lookup scans the inventory.

## Accepted profile

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) §§6.1.1 and 7.19,
[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§6.1.1.4, 7.19 and
7.33, and [errata](errata.md) 200505.4 and 250131.1 are the sources.
The implementation uses both byte orders and offset widths.
It accepts standard v5 tags, the five standard index attributes in any
order without duplicates, and the following forms.

| Attribute | Forms |
| --- | --- |
| CU, TU and parent | data1/2/4/8/16, udata and nonnegative sdata |
| DIE offset | ref1/2/4/8 and ref_udata |
| Type hash | data8 |

The `.llvm` profile also accepts the exact LLVM0700 augmentation and
its parent conventions, ref4/ref8 or flag_present. The latter means
there is no indexed parent pointer. See [LLVM's producer](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/llvm/lib/CodeGen/AsmPrinter/AccelTable.cpp).
The default profile rejects unknown augmentations, forms and tags.
A DIE offset is required. An explicit CU with a local TU is outside
this profile. ULEB and SLEB have [Wire's](wire.md) 64-bit bounds.
Hashed names must be ASCII. Hashless names are bytes. Unicode simple
folding, vendor fields and coverage of every required name are open.
The checks favor small tables and can take quadratic or greater time.
Bound inputs before processing untrusted files.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Names.Index.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Names.Index.Tests
lake env python3 docs/ssa/dwarf/name-index.py
```

The [synthetic tests](../../../Silmaril/Dwarf/Names/Index/Tests.lean)
cover both formats, both orders, a nameless parent, local and foreign
TUs, malformed offsets, missing terminators and a bounded suffix.
The [manual probe](name-index.py) compiles and links two translation
units without running the images. Use GCC, Clang, GNU binutils and
LLD with `--debug-names` on little-endian x86-64 ELF. Set `CLANG` and
`LLD` to select binaries. The [client](../../../examples/dwarf/NameIndex.lean)
compares known names and CU-relative DIE positions with GNU readelf at
`-O0` and `-O2`, including separate indexes and LLD's merged index.
Execution of this checker supplies regression evidence only.
