# Checking DWARF sibling links and reference targets

A reference can land on a real DIE and still be wrong. For example,
a sibling link can skip its immediate neighbor or a variable's type can
point to a subprogram. The opt-in [Legality reader](../../../Silmaril/Dwarf/Info/Legality/Defs.lean)
checks the roles below for every DIE, including the root. It uses
[whole-section traversal](info.md#whole-section-traversal).
The released profiles, catalog resolver and [packed reader](packed.md)
are unchanged.

## Check a set of sections

Call `Legality.decode profile inputs supplements`. Supply one
`Legality.Input` per logical section with its object ID, space, byte
order and relocated section map. Each map must include Abbrev.
Use the same ID for a DWARF 4 object's Info and Types sections, and a
distinct ID for each supplementary or standalone split object. Supply
the decoded `.debug_sup` descriptors if needed. Both byte orders and
both offset widths are supported under the existing strict DWARF 4/5
profiles. The input list may be empty.

The reader rejects repeated object/space pairs, traverses every section
from zero, then checks references in the combined catalog. This permits
forward links. Missing and ambiguous lookups return different errors.
Success returns the original units and descriptors. For an existing
catalog use `Legality.check` to check roles alone. That call does not
supply byte or structural evidence.

## Rules and scope

| Source | Required destination |
| --- | --- |
| `DW_AT_sibling` | The first record **after the entire subtree**, in the same unit. A non-null neighbor must have the same parent. A null neighbor closes that parent's child list. |
| `DW_AT_type` | A distinct DIE with a supported direct type tag in the target unit's version. Mutual recursion through distinct entries is allowed. |
| TU header `type_offset` | Exactly one non-root entry with a supported type tag, even if no signature refers to the unit. |
| `DW_AT_signature` | Final form `DW_FORM_ref_sig8`. Source and TU primary must both be supported types with the same tag. |
| `DW_TAG_imported_unit` | A required `DW_AT_import` pointing to the root DIE of a different normal or partial compilation unit. |
| Other reference-valued attributes | A unique non-null entry in the released resolver's domain. No extra tag rule applies. |

[Sibling](../../../Silmaril/Dwarf/Info/Legality/Sibling.lean) defines
`Following` by counting nested openings and closes in the actual
event suffix. A root has no sibling. Only unit-relative references or
ordinary Info section offsets can designate a sibling. A last child
can point to the beginning of the terminating null, including a
multi-byte null. It cannot point to its own subtree's close or beyond
the parent. The released `Catalog.checkLinks` requires a non-null DIE
for every reference. Use `Legality.sibling` to obtain the checked event
when a sibling denotes a terminator.

[Targets](../../../Silmaril/Dwarf/Info/Legality/Targets.lean) lists
the accepted direct type tags. V5 adds coarray, dynamic, atomic and
immutable types. The list excludes thrown-type and generic-subrange
entries. The same-tag proxy rule, distinct direct type and distinct
imported unit are conservative consumer choices. Rejection under these
rules alone does not establish nonconformance.

These checks do not recompute signature hashes, expand imports or
inherited attributes, detect general cycles, check every tag's required
attributes, or validate type layout or program state. Unknown vendor
names still require a supported strict profile. A framing-only prefix
cannot authorize this check. Object IDs, relocations, mapping of section
bytes, supplementary descriptors and inclusion of all relevant objects
are caller responsibilities. The full traversal is retained and repeated
list searches can take quadratic time.

## Use the proof

[Legality.Thms](../../../Silmaril/Dwarf/Info/Legality/Thms.lean)
exports `decode_sound`. Its certificate records distinct domains, the
exact supplied descriptors, complete traversals and the role predicates.
`all_entries` applies even to an independently established complete
index for any supplied input, by uniqueness of the byte traversal.

```lean
open Silmaril.Dwarf.Info

example {p : Profile} {xs : List Legality.Input} {cat : Catalog}
    {s : Legality.Input} {idx : Traversal.Index} {u : DebugUnit} {d : Die}
    (ok : Legality.decode p xs = .ok cat) (hs : s ∈ xs)
    (trace : s.Complete p idx) (hu : u ∈ idx.units) (hd : d ∈ u.entries) :
    Legality.EntryOK cat u d :=
  (Legality.all_entries (Legality.decode_sound ok) hs trace u hu).2 d hd
```

`sibling_target` gives the exact `idx.atStart` event in the source
unit. `type_target` and `signature_target` give the resolved target
and its non-null start in a complete input index. `imported_unit`
extracts the required attribute and root. Apply `resolved_start` to
its link or any other resolved reference for the start witness.

## Standards and tests

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) §§2.3, 2.7, 3.1.2,
5.5.1, 7.5.1.2 and 7.5.3 and [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf)
§§2.3, 2.7, 3.2.5, 5.7.1, 7.5.1.3 and 7.5.3 describe the relevant
relationships. [Issue 181019.1](https://dwarfstd.org/issues/181019.1.html)
clarifies that the import names a unit **entry**.
[Issue 180517.1](https://dwarfstd.org/issues/180517.1.html) concerns
the type of a tagless variant. The type rule checks a present link on
that tag too, without inferring whether a discriminant is required.

The [kernel tests](../../../Silmaril/Dwarf/Info/Legality/Tests.lean)
include wrong targets that pass ordinary link resolution, padded nulls,
indirect forms, a big-endian TU, a partial-unit import and supplementary
identities. The [client](../../../examples/dwarf/Legality.lean) and
[readelf comparison](../../../tests/dwarf/legality.py) use the
[linked GCC and Clang fixtures](../../../tests/dwarf/info.sh).
They compare destination offsets and independently check the next
sibling by depth. These compiler comparisons run outside the kernel.

```sh
lake build --wfail +Silmaril.Dwarf.Info.Legality.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Info.Legality.Tests
bash tests/dwarf/info.sh --legality
```

See [Info](info.md#reproduce) for the joint axiom audit.
