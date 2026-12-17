# Follow a GNU local from section bytes to a value check

Use [GnuClient.Defs](../../../Silmaril/Dwarf/Location/GnuClient/Defs.lean)
for execution and [GnuClient.Thms](../../../Silmaril/Dwarf/Location/GnuClient/Thms.lean)
for proofs. The names are under `Silmaril.Dwarf.Location.GnuClient`.
This opt-in reader connects the [GNU DIE companion checks](gnu-views.md)
to the [separate view and location list reader](location-gnu-views.md).
It derives the packet boundaries, including those before the selected
list, without a caller-supplied inventory.

## Read a local

1. Supply an `Info.Sections` map with the complete relocated
   `.debug_abbrev`, `.debug_info` and `.debug_loclists` of one object.
   Call `GnuClient.decode sections objectId`. It returns an index or
   an error. Keep the unit and bindings from this same call together.
2. Identify the intended local among `idx.unit.entries` and call
   `idx.lookup die.pos`. Positions are absolute in `.debug_info`.
   A header, null entry, interior byte or DIE without a GNU location
   binding gives `none`. The returned `b.owner` includes the DIE,
   parent link and both section offsets.
3. At an independently known `GnuViews.Point`, `b.locals.select point`
   yields all applicable expressions. To check the producer's claim,
   use `b.locals.check (some point) frames scope machine base fuel expected`.
   Require `.ok true`. Missing context is an error. Disagreement
   with the expected source value gives `.ok false`.

## What the proofs establish

* `complete` proves a whole-section interpretation of Info and Abbrev,
  applicability of GNU attributes and exact coverage of the list
  contribution. The CU supplies the address width, format and initial
  base. All projected location pairs are sorted by view offset. Each
  stream begins immediately after the preceding terminator or header.
  The walk reaches the physical end.
* `unique` proves that **any two** interpretations satisfying
  `Complete` for these bytes are identical. The grammar specifies
  the owners as a set and requires a contiguous layout. It does
  not assume a sorting algorithm or DIE order. `no_alias` excludes
  shared view or list starts among distinct GNU bindings.
* `covered` gives a binding for every DIE with `DW_AT_GNU_locviews`.
  `lookup_iff` characterizes all hits. `linked` recovers the exact
  Info record, both checked attributes on that DIE and
  `GnuViews.Bound` with a **derived** prefix. This binds one ULEB128
  pair to each bounded description, preserving equal-PC ranges.
* `verified` adds pointwise truth for every applicable copy under
  the given frame, scope, machine and expected value. The client
  still has to justify which DIE and view represent a source state.
  Exchanging two entire pairs on two DIEs can give a different,
  equally well-formed producer claim.

## Supported layout

This deliberately narrow GCC profile accepts one ordinary little-endian
DWARF 5 CU with four- or eight-byte addresses and a direct
`DW_AT_low_pc` in `DW_FORM_addr`. The entire list section must be
one flat contribution of the same DWARF32/64 format with zero offset
entries. Its payload must consist entirely of adjacent nonempty view
streams and terminated lists, each claimed by one GNU local DIE.
No ordinary lists between packets, padding, unused payloads or
shared packets are accepted. These restrictions are specific to this client. Other
attributes pointing into the section do
not become GNU owners.

The [Info traversal](info.md#whole-section-traversal) and
[view reader limits](location-gnu-views.md#guarantees-and-limits)
apply. Bound input sizes externally. The client supplies no address
index or base-type resolver. It does not reconstruct logical views,
interpret inline entry views, validate every DIE link, infer source
identity, certify relocation or grant memory access. Use the
lower-level readers for layouts outside this profile.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Location.SectionTests +Silmaril.Dwarf.Location.Tests +Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Location.SectionTests
lake env lean -DwarningAsError=true tests/dwarf/LocationAxioms.lean
lake env python3 -B tests/dwarf/gnu_client.py
```

The [Lean regressions](../../../Silmaril/Dwarf/Location/GnuClient/Tests.lean)
include reversed order, aliases, interior offsets and extra bytes.
The [GCC fixture](../../../tests/dwarf/gnu_client.py) builds two
optimized locals in both formats with positive and negative input.
The [Lean client](../../../tests/dwarf/GnuClient.lean) identifies
unique inline names, the common subprogram parent and frame expression
in the traversed DIEs. It compares range endpoints with statement
views from readelf and the function symbol. It checks source values
against GDB registers at function entry in a stripped executable.
Only the mutations use pyelftools to locate attribute bytes.

Swapping both fields between live locals preserves structural success
but fails both value checks. Copying one pair onto the other DIE
passes companion checks but fails the packet walk. These are finite
Linux x86-64 tests. They assume the tools, source-to-statement
mapping and function-entry ABI. Executable comparisons are separate
from the kernel proofs.

## References

[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.6.2, 7.5,
7.7.3 and 7.29 and the [errata](errata.md) cover the standard
structures. Alexandre Oliva's [Location View Numbering](https://www.fsfla.org/~lxoliva/papers/sfn/dwarf6-sfn-lvu.txt)
describes the GNU separate streams. [DWARF issue 170427.1](https://dwarfstd.org/issues/170427.1.html)
was deferred. See the [GCC debugging options](https://gcc.gnu.org/onlinedocs/gcc/Debugging-Options.html)
for producer switches.
