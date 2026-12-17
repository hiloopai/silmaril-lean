# Retaining GNU view attributes in DWARF 5

Optimized GCC output can use two extra attributes to distinguish source
positions at the same instruction address. Import
[GnuViews.Defs](../../../Silmaril/Dwarf/Info/GnuViews/Defs.lean)
for execution and [GnuViews.Thms](../../../Silmaril/Dwarf/Info/GnuViews/Thms.lean)
for the contracts. The new profile is opt-in.

## Select the evidence you need

| Call | Evidence on success |
| --- | --- |
| `Traversal.decode .standard` or `.gnuFlags` | The existing strict profiles reject both names. |
| `Framing.start` followed by a checked probe | [Record boundaries](framing.md) through the reached prefix. The fallback can frame additional opaque vendor names. |
| `Traversal.decode .gnuViews` | A [complete traversal](info.md#whole-section-traversal) with exact raw forms and unsigned values. Neither GNU attribute is a DIE reference. |
| `GnuViews.decode endian sections objectId space` | The same index, with the tag and companion rules below checked for every present GNU view attribute. |
| `Legality.decode .gnuViews inputs` and `GnuViews.check cat.units` | Combine [DIE target checks](legality.md) with the companion checks. Require success of both. |

The raw profile inherits the GNU flags and adds only these two
names in v5. Use the ordinary Info and Abbrev section bytes after
relocations. The final form is checked even after an indirect selector.
All other names use the same form and class rules as `.gnuFlags`.
V4 inputs still reject the view names in all three strict profiles.

## Applicability policy

The additional check accepts these shapes in ordinary DWARF 5
compilation units. It requires unique attribute names and both
fields on the same DIE. Fields may occur in either order.

| GNU attribute | Final form and raw class | DIE tag | Required companion |
| --- | --- | --- | --- |
| `DW_AT_GNU_locviews` (0x2137) | `DW_FORM_sec_offset` (0x17), `.loclistsptr` | `DW_TAG_variable` or `DW_TAG_formal_parameter` | `DW_AT_location` in `DW_FORM_sec_offset` |
| `DW_AT_GNU_entry_view` (0x2138) | `DW_FORM_data1` (0x0b), `.constant` | `DW_TAG_inlined_subroutine` | `DW_AT_entry_pc` in `DW_FORM_addr` |

Use `d.attribute name` to distinguish absence. For a present attribute
`a`, `GnuViews.project u.header d a` returns
`some (.locations viewsOffset locationOffset)` or
`some (.inlineEntry view entryPC)` exactly when the pair satisfies
`Applies`. Failed projection supplies no pair. The two offsets
fit the unit's DWARF32 or DWARF64 offset width. The view fits one byte
and the entry address fits the address width.

**Both offsets remain opaque.** The class `.loclistsptr` identifies
the section family. The view offset is neither a DIE reference nor
a certified location-list start. Even a missing `.debug_loclists`
section or an offset beyond it can pass these checks. Contents,
bounds within contributions, matching counts, view numbering, address
ranges, correspondence with line rows and truth against program state
all require independent evidence. The same limitation applies to the
entry view and its address.

These are selected GCC producer shapes, without a claim of exhaustive
GNU support. Indexed locations, expression companions, other entry
view widths, split-unit applicability and the alternate
`-gvariable-location-views=incompat5` representation are outside
this check. No list parser or evaluator is invoked.

## Use the proofs

`locviews_iff`, `entry_view_iff` and `unchanged` describe exactly
where the class table changes. `raw` applies to every DIE in any
complete traversal, including independently established traversals.
`project_iff` characterizes single-DIE projection. `pair_members`
recovers both original attributes and excludes a DIE reference on
either field. `decode_iff` separates raw traversal success from
applicability and `complete` supplies both byte evidence and the
all-DIE guarantee.

```lean
open Silmaril.Dwarf Silmaril.Dwarf.Info

example {e : Wire.Endian} {src : Sections} {obj : Nat} {idx : Traversal.Index}
    {u : DebugUnit} {d : Die} {a : Attribute}
    (ok : GnuViews.decode e src obj .info = .ok idx)
    (hu : u ∈ idx.units) (hd : d ∈ u.entries) (ha : a ∈ d.attrs)
    (name : a.name = 0x2137) :
    ∃ x, GnuViews.Applies u.header d a x :=
  (GnuViews.decode_iff.mp ok).2 u hu d hd a ha (.inl name)
```

## References and tests

[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§7.1 and 7.5
describe the user range and the standard forms. Indirect selectors
follow [issue 221114.1](https://dwarfstd.org/issues/221114.1.html).
The [GCC 14.2 registry](https://gcc.gnu.org/git/?p=gcc.git;a=blob_plain;f=include/dwarf2.def;hb=releases/gcc-14.2.0)
assigns the two numbers. The [GCC debugging options](https://gcc.gnu.org/onlinedocs/gcc-14.2.0/gcc/Debugging-Options.html#index-gvariable-location-views)
describe variable location views and inline points.
[DWARF proposal 170427.1](https://dwarfstd.org/issues/170427.1.html)
was deferred. These names are GNU extensions.

The [kernel vectors](../../../Silmaril/Dwarf/Info/GnuViews/Tests.lean)
exercise missing and wrong companions, opaque offsets with no target
section, bad forms, duplicates and strict rejection.
The [compiler comparison](../../../tests/dwarf/gnu_views.py) builds a
small linked C example with two inline calls at two optimization levels
and both widths, plus controls with views disabled. GNU readelf
independently supplies the tags, positions, forms and values. The
[client](../../../examples/dwarf/GnuViews.lean) receives only Info
and Abbrev and separately checks ordinary DIE links. These compiler
comparisons run outside the kernel.

```sh
lake build --wfail +Silmaril.Dwarf.Info.GnuViews.Tests +Silmaril.Dwarf.Info.Legality.Defs
lake env leanchecker --fresh Silmaril.Dwarf.Info.GnuViews.Tests
python3 -I tests/dwarf/gnu_views.py
```

See [Info](info.md#reproduce) for the joint axiom audit.
