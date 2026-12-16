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
Hashed names must be UTF-8. Vendor fields and coverage of every
required name are open.
The checks favor small tables and can take quadratic or greater time.
Bound inputs before processing untrusted files.

## Unicode hashing

[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§6.1.1.4.5 and 7.33
use Unicode 9.0.0 common and simple mappings with U+0130 and U+0131
both mapped to U+0069. Simple folding preserves scalar count, although
UTF-8 byte length can change. It does not normalize strings or perform
full or locale-dependent folding. Equality still compares original bytes.

[Folding.hash?](../../../Silmaril/Dwarf/Names/Folding/Defs.lean) rejects
embedded NUL and malformed UTF-8. The [proofs](../../../Silmaril/Dwarf/Names/Folding/Thms.lean)
characterize the scalar mapping by interval membership and the word
by the unbounded DJB polynomial on the folded octets, reduced modulo
2³². The kernel checks disjoint intervals and valid target scalars.
`Table.HashValid.hashAt` gives this hash at every position when buckets
are present. Hashless indexes keep arbitrary string bytes.

The [interval data](../../../Silmaril/Dwarf/Names/Folding/Ranges.lean)
are derived from Unicode, Inc.'s
[CaseFolding.txt, version 9.0.0](https://www.unicode.org/Public/9.0.0/ucd/CaseFolding.txt)
under the [Unicode license](Unicode-LICENSE.txt). The offline
[comparison](case-folding.py) requires SHA-256
`37d40cf8c2c35637f4a04e746814e1fc4eb764c272bed9238a87ee96a4866857`.
It compares all 1,327 mappings including both additions. The Lean
proof is relative to the interval data and Lean's string operations.
Correspondence to the external file is tested separately.

## Check the DIE claims

Use [Links.Defs](../../../Silmaril/Dwarf/Names/Links/Defs.lean) and
[Links.Thms](../../../Silmaril/Dwarf/Names/Links/Thms.lean), in
`Silmaril.Dwarf.Names.Links`. The inputs must have consistent object
identities, section selection, relocation and byte order.

1. Run `localObject profile endian obj sections` to get a context
   whose units come from [Info](info.md)'s whole-section traversal of
   the selected info and abbreviation bytes. For split objects, add
   separately traversed DWO units and select their strings by object ID.
2. Run `readChecked ctx obj cursor` for v5. Its error distinguishes an
   index or missing string section (left) from a catalog or claim failure
   (right). On success `readChecked_sound` supplies both the byte grammar
   and `Linked`. For a previously read table, use `check` for linkage alone.
3. For public sets, follow `readPublic` with
   `checkPublic ctx obj .names set` or `checkPublic ctx obj .types set`.
   This checks the exact CU extent, DIE start, tag category and spelling.
   The version of the set is independent of the CU version.
4. Use `Linked.lookup` and `AtDie.unique` for each hit. Ambiguous
   *names* are normal. Ambiguous unit or DIE starts fail. The low-level
   `target` and `checkEntry` alone omit whole-catalog validation.

The whole-table checks require well-formed, pairwise disjoint units and
listed headers even when unused. A skeleton and split CU must have one
common DWO ID and distinct objects. For a foreign TU, an available CU
locator restricts the signature search to that split object. Without one,
the match must be unique across all supplied split objects. A TU entry
can identify a DIE other than its primary. Signature **identity** is
checked. Use [verifyCatalog](type-signatures.md) separately to verify
the primary's digest.

A numeric parent selects a unique entry, in the same resolved unit.
`Nearest` follows the DIE parent chain across unindexed positions only.
Every step decreases the DIE position, even for forward pool pointers.
Absent parents and LLVM flags make no ancestry claim. Local names override
a single specification or abstract origin at each hop. The terminal
string is read in its owning unit. V5 includes linkage aliases for
subprograms and inlines, and the anonymous namespace spelling.

A present CU type hash must serialize to the last eight MD5 octets of
a derivable type description (§§6.1.1.2 and 7.32). This uses the
[signature profile](type-signatures.md), including its supported tags,
attributes and digest implementation. TU type hashes are rejected.
Name inheritance and type expansion default to 4096 steps. Exhaustion
fails. A matching digest cannot establish semantic equivalence of types.

The checks certify the claims of **present** entries. They do not
enforce all inclusion, exclusion or deduplication rules of §6.1.1.1–3,
reconstruct v4 qualified member names, validate every origin edge's
language-specific semantics, or prove that DIEs describe the program.
Use [inventory comparison](name-coverage.md) to check intended emissions
against independent compiler facts.
Object discovery, DWP slicing and DWO ID authenticity are external.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Names.Index.Tests +Silmaril.Dwarf.Names.Links.Tests
lake build --wfail +Silmaril.Dwarf.Names.Folding.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Names.Folding.Tests
python3 docs/ssa/dwarf/case-folding.py /path/to/CaseFolding.txt
lake env leanchecker --fresh Silmaril.Dwarf.Names.Index.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Names.Links.Tests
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
Four C++ cases use local and foreign TUs, parent pointers and linkage
aliases. They compare positions with `llvm-dwarfdump` (set `DWARFDUMP`
to choose the binary). A Greek case checks a real hash
collision between distinct spellings. All cases validate claims against independent
section traversal. The [linkage tests](../../../Silmaril/Dwarf/Names/Links/Tests.lean)
also compare type hashes in both byte orders with an independent digest
vector and mutate parents, offsets, tags, unit identities and names.
Execution of these checks supplies regression evidence only.
