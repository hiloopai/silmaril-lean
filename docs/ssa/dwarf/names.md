# Name and address lookup

[Definitions](../../../Silmaril/Dwarf/Names/Defs.lean) and
[theorems](../../../Silmaril/Dwarf/Names/Thms.lean) use the namespace
`Silmaril.Dwarf.Names`. See [sources and coverage](README.md).

For multi-unit tables, parent entries and independent byte grammars, use
the [bounded name-index reader](name-index.md). To detect missing names,
use [exact inventory comparison](name-coverage.md). For checked CU links
and segmented or flat address lookup use [Aranges](aranges.md). The profiles below
describe the original symbol and range projections.

## Reading one set

Each parser consumes one bounded contribution and leaves the next unread.
Use `p.run cursor` to decode or `verified p cursor inventory` to also
check an independently supplied list. Parse errors, disagreement
(`ok none`) and validated empty inventories are distinct.

* DWARF 4 §6.1.1 `publicNames` reads version 2 `.debug_pubnames` and
  `.debug_pubtypes`. It checks the nonzero unit-relative DIE offset
  against the advertised CU extent. GCC may emit these even with
  DWARF 5 units. GNU descriptor-byte variants are outside this profile.
* DWARF 4/5 §6.1.2 `addressRanges` reads version 2 `.debug_aranges`
  sets with flat 1/2/4/8-byte addresses. It aligns tuples relative to
  the set, checks against wrapping, and requires a zero pair.
* DWARF 5 §§6.1.1, 7.19 and 7.33 `nameIndex` reads `.debug_names` with one compilation
  unit, no type units, and strings from the supplied `.debug_str`.
  Hashless tables preserve raw bytes. Hashed tables require ASCII,
  case-folded DJB hashes and contiguous groups in bucket order.
  The augmentation is a sequence of bytes with length divisible by four
  (erratum 200505.4). The default requires an empty augmentation. Explicit opt-in allows
  the exact `LLVM0700` spelling for this projection.

The version 5 projection accepts class, enumeration, structure, typedef,
union, base type, subprogram, variable and namespace tags. It requires
`DW_IDX_die_offset` with `DW_FORM_ref4` or `DW_FORM_ref8`. Only
the LLVM0700 extension permits a following `DW_IDX_parent` with
`DW_FORM_flag_present`. Section 7.19 specifies a constant-class parent. The entry pool
must follow name order with only zero padding after the final list.
A numeric parent would be relative to the start of the entry pool
(erratum 250131.1). Other forms, Unicode folding, cross-unit search, parent traversal,
type hashes and vendor attributes are open. Tags and parent flags are
outside the returned observation. Neither reader validates DIE boundaries.

## Independent validation

A symbol consists of name bytes, CU section offset and CU-relative DIE
offset. A range consists of CU section offset, start and length.
Choose the same indexed subset and object in the compiler's symbol map
or code layout. `validate_iff` and `verified_iff` prove exact agreement
as sets. `name_correct` and `address_correct` then give membership in
both directions for **every** query, including ambiguous names and
overlapping half-open intervals. Lookups scan the decoded inventory.
Order and multiplicity are outside the contract. The interval partition
must agree exactly, even if different partitions cover the same PCs.

These results validate the projected facts. General correctness of the
table readers and hash checks against the wire grammar remains open.

## Check

```sh
lake build --wfail +Silmaril.Dwarf.Names.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Names.Thms
lake env bash tests/dwarf/names.sh
```

The [client](../../../examples/dwarf/Names.lean) uses little-endian ELF,
GCC, Clang (`CLANG` override) and GNU binutils. It checks the symbols
of a known one-function program against CU-relative DIE positions from
`readelf` and GCC ranges against `nm`. These are consistency tests
within the linked object. They do not certify the producer.
