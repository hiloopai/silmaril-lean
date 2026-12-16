# Check a DWARF 5 package

Use `Silmaril.Dwarf.Package.readSections` for a complete CU/TU directory
and a catalog of decoded split units. Import
[Original.Defs](../../../Silmaril/Dwarf/Package/Original/Defs.lean) for
all operations and [Package.Thms](../../../Silmaril/Dwarf/Package/Thms.lean)
for the proofs. The original [cell selector](#select-a-single-cell)
remains available.

The model follows [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf)
§§3.1.2–4, 7.3.3–5, 7.5.1 and 7.32. The [errata inventory](errata.md)
pins the corrections including [issue 221203.1](https://dwarfstd.org/issues/221203.1.html)
on split-unit inheritance and relative offsets. There is no standard
[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) package profile here.

## Read and verify

1. Supply one package object ID, byte order and section table. Use
   `.cuIndex` and `.tuIndex` for the indexes. Map logical keys such as
   `.info` to the corresponding `.dwo` sections. The string pool
   `.debug_str.dwo` is shared. Supply externally relocated executable
   sections separately.
2. Run `readSections objectId endian sections`. The optional `Config`
   selects the Info profile, GCC signature proxies and per-primary
   traversal limit. The defaults are standard, proxies disabled and
   4,096 traversal steps. The CU index is required. An absent TU index
   supplies no rows. An empty package yields no identities.
3. On success, inspect `bundle.rows`. Each row has a CU or TU `key`,
   an original zero-based `raw` unit and a package-coordinate `unit`.
   `bundle.info` exposes the analytical catalog for references, names
   and storage. `bundle.types` is the corresponding signature checker.
4. Run `bundle.pair executable offset dwoId` with the expected skeleton
   start and compilation unit ID. Both units must be unique, in distinct
   objects, with matching address sizes. This checks one requested pair.
   The executable and package must use the supplied byte order.
5. To compare external split data, run
   `bundle.matchesOriginal row originalSections`. Supply exactly one
   original info unit and its abbreviation and string sections.
   The two mandatory byte strings and every resolved DIE string must
   agree. Rewritten string offsets and differently ordered string pools
   are allowed.
6. For an actual variable or member in the catalog, run
   `bundle.verifyType source expected origin key compiler`.
   The type attribute must resolve directly or through a supported
   signature declaration at the root. The
   [type closure](type-closure.md) checks the transitive storage graph,
   nominal identities and alignment against independent compiler facts.

An invalid index, extent, split header identity, unit decoding,
relocation, catalog reference or primary signature fails package reading.
Missing skeletons, ambiguous matches, wrong expected offsets and missing
compiler observations fail their respective checks. Structural validity,
agreement with original files and agreement with compiler storage are
separate claims.

## Index and partition contracts

[The index checker](../../../Silmaril/Dwarf/Package/Index/Thms.lean)
establishes an exact full-section byte image in either byte order.
It checks header version and padding, sizes, unused slots, distinct
row IDs and signatures, reachable occupied slots, legal distinct
columns, nonempty required cells and representable offsets and sizes.
The empty index is a 16-byte header with zero counts. Otherwise the
slot count is a power of two with load strictly below two thirds.
A zero signature in an occupied slot is legal.

Both kinds require info and abbreviations at **every row**. TUs may
also name line and string-offset contributions. CUs may additionally
name location lists, range lists and macros. Missing cells have two
zeroes. CU IDs and TU signatures occupy separate key domains.

`Index.full_cycle` proves the first table-size candidate positions
visit every slot exactly once. `Index.advance` connects them to the
double-hash recurrence. The actual probe stops at a match or an empty
slot. `Index.Hash.lookup`, `.absent` and `.unique` characterize its
answer against the entire one-based row map. They cover absent
signatures as well as collisions.

[The directory checker](../../../Silmaril/Dwarf/Package/Partitions/Thms.lean)
requires dense, unpadded contributions as a strict profile. Every
indexed cell must have backing bytes. CU and TU info ranges together
tile the entire section. Auxiliary ranges can coincide exactly.
Partial overlaps, uncovered bytes and out-of-range extents fail.
`Tiles.cover` gives a unique containing extent at every byte.
The merged string pool has no row boundaries.

Use `bundle.dir.translate? key offset width` for a **nonempty**
range entirely within one indexed contribution. A relative start
of 3 and width 2 in a four-byte cell fail even if the next cell
exists. `Directory.translate?_iff` specifies the exact addition of
the base after checking the range. `Directory.partition_iff`
characterizes the selected zero-based slice.

## Physical identity and inheritance

[Unit decoding](../../../Silmaril/Dwarf/Package/Units/Thms.lean)
uses [Info](info.md) on the original local slices. One cell must
contain exactly one split unit. Its header kind and ID or signature
must agree with its index key. The original header and abbreviation
and DIE payloads satisfy Info's byte contracts. The analytical view
adds the info origin to entry spans, parents, terminators and the
unit start and end. It rebases abbreviation and supported section
offsets, and materializes DIE strings as literal octets resolved
inside the row. It preserves reference attributes. This view cannot
be serialized as an unchanged original unit.

[The catalog contracts](../../../Silmaril/Dwarf/Package/Catalog/Thms.lean)
give the following guarantees.

* `readSections_sound` binds the inputs to one section table.
  `Bundle.Valid.originalReference` resolves every original reference
  from the translated DIE. `Bundle.Valid.unitRelative` gives the
  same owner and the exact physical offset for a local reference.
* `Bundle.Valid.primary` relates every TU index key to the original
  split header, the physical primary DIE position and a recomputed
  [type signature](type-signatures.md).
* `Bundle.pair_sound` gives the decoded executable skeleton's byte
  evidence and uniqueness on both sides. `Pair.attribute?` returns
  the owning unit ID with the attribute. Low and high PC, ranges,
  statement list, compilation directory and address base come from
  the skeleton. Absent inherited values remain absent. String and
  range list bases belong to the split unit. The query does not
  merge or validate producer-specific duplicate metadata.
* `Bundle.verifyType_sound` gives the actual type reference, an
  independently checked closure and rooted graph correspondence.
  [Original-file comparison](../../../Silmaril/Dwarf/Package/Original/Thms.lean)
  gives byte equality and Info string-value witnesses in both pools.

## Limits

This checks whole index images, indexed section extents, info units,
DIE references and supported primary signatures. Section offsets
in DIEs are checked for a valid starting byte. A consumer must also
check the length and semantics of the referenced data. This API does
not interpret auxiliary line programs, macros, list indexes, address
indexes, location expressions, unreferenced strings or executable
addresses. Use the local partition and the appropriate section reader
for these tasks. The type-signature and storage checks have the
bounded profiles linked above. The index image check proves soundness
on success, without claiming all valid DWARF producers are accepted.

The caller identifies the executable, package and original files.
Neither a matching DWO ID nor a recomputed 64-bit signature proves
authenticity, collision freedom or file provenance. There is no ELF
discovery, relocation, file-alignment check, supplementary checksum
verification, version 2 index support or GNU DWARF 4 split decoding.
Offsets and sizes in the matrices must fit unsigned 32-bit fields.
The reference implementation scans lists and compares whole units.
It favors small validation jobs.

## Select a single cell

The original [definitions](../../../Silmaril/Dwarf/Package/Defs.lean)
include `readIndex`, `select` and `matchesBytes`. Run
`(readIndex endian).run (.ofBytes data)` for the sparse entries.
`select sections entries signature kind` returns a bounded cursor,
`ok none` on absence, or an error on ambiguity or invalid backing.
`select_iff` and `matchesBytes_iff` specify the selected extent and
byte comparison. This smaller interface checks only the selected extent.
Use `Index.decode` for a whole index or `directory` for both indexes
and their backing extents without requiring type signature support.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Package.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Package.Tests
export CLANG="$(lean --print-prefix)/bin/clang"
export DWP=llvm-dwp-19
lake env bash tests/dwarf/package.sh
bash tests/dwarf/package-identity.sh
```

The [kernel tests](../../../Silmaril/Dwarf/Package/Tests.lean) cover
both byte orders, an occupied zero signature, actual split IDs,
collisions, missing and forbidden cells, overlaps and translation.
The [linked-image driver](../../../tests/dwarf/package-identity.sh)
and [client](../../../examples/dwarf/PackageIdentity.lean) check
two CUs each from GCC and Clang and two CUs plus two TUs from GCC.
They compare each original split unit, pair linked skeletons and
validate C layouts asserted by the compiler. Mutations include
a changed member name in the merged pool, wrong CU ID, missing TU
index, extra info byte and a cross-partition read. The TU fixture
uses GCC's two identically named ELF info sections. The original
[cell tests](../../../tests/dwarf/package.sh) and
[client](../../../examples/dwarf/Package.lean) also compare a G++
split type unit. All executable fixtures target little-endian
x86-64 Linux with GNU binutils and LLVM's package tool.
