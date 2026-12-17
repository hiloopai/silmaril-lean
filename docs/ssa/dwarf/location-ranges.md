# Check a scope and its applicable locations

Import [RangeLists.Defs](../../../Silmaril/Dwarf/Location/RangeLists/Defs.lean)
for execution and [RangeLists.Thms](../../../Silmaril/Dwarf/Location/RangeLists/Thms.lean)
for proofs. The [Location headers](location.md) also export both. Names
below are in `Silmaril.Dwarf.Location.RangeLists`.

## Choose the input and the evidence for a start

Use a `Location.ListRef` from the attribute. A direct reference contains
a section and a section-relative offset. A v5 indexed reference carries
the section, the offset-array base and a zero-based index. The
[Bindings reader](../../../Silmaril/Dwarf/Bindings/Sections/Defs.lean)
provides `SectionInputs.listRef` for these forms.

1. Supply relocated section bytes, the referencing CU's context and
   DWARF format. Call `sectionCursor sections kind version format ref`.
   V4 returns the whole section. V5 uses [Tables](tables.md) to select
   the contribution containing the offset or array base and checks its
   format. An input cursor obtained another way needs an independently
   established origin. V5 cursors start at the initial length.
2. Construct `Input` with that cursor, context, format, optional initial
   CU address and optional independent list starts. Coordinates stay
   section-relative, even in a later contribution.
3. Call `ranges input ref` to recover ordered nonempty spans. Call
   `locations input ref` for [piecewise locals](location-pieces.md).
   Each section has its own cursor and inventory.

| Source of starts | Acceptance condition |
| --- | --- |
| V5 with a nonempty offset array | Read every slot relative to the start of the array. The direct or indexed target must be among those starts. An additional inventory, if supplied, must agree as a set. |
| V4 or v5 without slots, with an inventory | The direct reference must name one of the supplied section-relative starts. |
| V4 or v5 without slots or an inventory | Only a direct reference to the payload origin can succeed. |

For example, if two legacy lists start at offsets 0 and 40 with a gap
between them, supply `some [0, 40]` from a producer layout or another
independent source. Lookup parses both through their terminators and
rejects the second start if the first list consumes byte 40. Deriving
this inventory from the single reference under test would provide no
independent evidence about competing starts.

For GNU v5 view pairs associated with equal-PC location rows, use
[logical point selection](location-gnu-views.md) before discarding empty
address intervals.

## Structural guarantees

The [header grammar](../../../Silmaril/Dwarf/Location/RangeLists/Header/Defs.lean)
and [range grammar](../../../Silmaril/Dwarf/Location/RangeLists/Grammar/Defs.lean)
use wire digits, cursor partitions and arithmetic equations. Neither
invokes the reader. The released readers are unchanged.

* `sectionCursor_iff` characterizes section and contribution selection.
  `header_iff` covers the initial length, version, address width,
  segment-selector width, four-byte entry count and exact offset-array
  extent. `slot_count`, `resolve_iff` and `slots_iff` bind indexed
  targets to the digits at each slot.
* `record_iff` and `readSpans_iff` characterize the released readers
  in both directions. A complete list fits the byte budget. Indexed
  addresses use the CU resolver. Base selections affect subsequent
  relative pairs. Equal endpoints cover no PCs.
* `lookup_iff` requires every declared list to terminate and every
  distinct declared start to lie outside the others. `no_interior`
  gives the exclusion for any such list. `supplied_spec` gives
  membership in the independent inventory.
* `ranges_iff` also requires disjoint intervals for the selected list.
  `decodeRanges_of_bytes` proves agreement with the released reader.
  `locations_iff` connects the selected location blocks and default
  to the [location-list grammar](location-lists.md) and CU base changes.

## Compare with the producer

Use `Claims.link` to resolve both section references in one CU.
`link_iff` characterizes the resulting structural evidence. Then call
`linked.check actualScope frames machine base fuel expected`. Supply
the intended scope, frame address and local value independently. A
successful check gives equal coverage at **every** PC, a current PC
inside that scope and agreement of every applicable frame and local
copy at that state. `linked_verified` lifts the rule to independently
specified live states. Empty scopes are legitimate structural results
but cannot certify an observation. Metadata grants no access to memory.

## Profile and limits

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) §§2.17.3 and 7.24 cover
address pairs in `.debug_ranges`, including base selection and the zero
terminator. [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.17.3,
7.25 and 7.28 cover RLE codes 0–7 and `.debug_rnglists`. See §§2.6.2,
7.7.3 and 7.29 for location lists, §§7.4 and 7.34 for formats and
section layout, and the [errata review](errata.md) for issue 211022.1
on equal endpoints.

* Flat little-endian 1/2/4/8-byte addresses, DWARF32/64 offsets and
  at most ten bytes and 64 bits per unsigned LEB field. Reversed
  endpoints, overflow, unavailable bases or indices and unknown tags
  are errors. All declared range lists must resolve under the supplied
  CU context. Only the selected range list is checked for disjoint PCs.
* The boundary theorem is **relative to the declared starts**. The
  inventory may be unordered and may repeat an entire list. Shared
  tails are unsupported. Gaps and suffixes remain opaque. Unlisted
  starts, legal padding, producer completeness, GNU views, relocations,
  split-unit association and address/type resolver correctness require
  separate evidence. A forged inventory can omit a competing list.
  For gap-free location streams, the [packed reader](location-lists.md)
  instead proves reachability from the known origin.
* Each inventory and offset array is limited to 1,024 entries. Lookup
  compares starts quadratically and may reread aliases. Scope comparison
  is quadratic in interval count. Bound section sizes externally.
  Location selection retains simultaneous copies and uses the default
  only in gaps. Inactive expressions remain uninterpreted.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Location.SectionTests +Silmaril.Dwarf.Location.Tests +Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Location.SectionTests
lake env lean -DwarningAsError=true tests/dwarf/LocationAxioms.lean
lake env python3 -B tests/dwarf/location_compilers.py
```

The [Lean fixtures](../../../Silmaril/Dwarf/Location/RangeLists/Tests.lean)
exercise nonpacked starts, both offset widths, mixed contributions,
all RLE codes, unavailable locations and malformed inputs.
The [compiler test](../../../tests/dwarf/location_compilers.py) and
[Lean client](../../../tests/dwarf/LocationCompiler.lean) check linked
Linux x86-64 output against symbol extents and stripped register
snapshots. All eight GCC/Clang cases reject every interior range
offset. The four packed cases also check the emitted frame and local,
reject an incomplete scope and reject a changed frame. The fixture
checks the leaf prologue before assuming the CFA is the stack pointer
plus eight. The ABI and external tools are assumptions.
