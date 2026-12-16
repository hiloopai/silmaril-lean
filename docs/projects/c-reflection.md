# Typed fields and alternatives in C storage

Use `Silmaril.CReflect` to index a declaration's members before allocating a
value or defining a codec. The imports are opt-in. Each row adds evidence to
the preceding one.

| Import under `Silmaril.Prelude.CReflect` | Evidence | What you can ask |
| --- | --- | --- |
| [Defs](../../Silmaril/Prelude/CReflect/Defs.lean) | `HasShape T` | Which semantic variants and fields exist? What are their names and Lean types? |
| [Geometry](../../Silmaril/Prelude/CReflect/Geometry.lean) | `HasBinding T ι` or `HasBindingIn abi T ι` | Which physical groups in the selected tree store them? |
| [Typed](../../Silmaril/Prelude/CReflect/Typed.lean) | `CTypeLike T ι` or `CTypeLikeIn abi T ι` | Do the declared child types' providers describe that storage? |
| [Projection](../../Silmaril/Prelude/CReflect/Projection.lean), [Thms](../../Silmaril/Prelude/CReflect/Thms.lean) | Projections and laws | Where does each member land? Which bounds and alignments hold? |

## Describe a declaration

`Slots` supplies `count`, an `Index` type, a bijection with `Fin count`,
and `name` and `type` functions on that index. `Slots.ofFin n names types`
uses declaration ordinals directly. Alternatively, keep an existing field
enumeration and supply `toFin`, `fromFin` and their inverse laws. `Thms`
packages these as `equivFin`. Names need not be unique. The index determines
the position. A schema can give a symbolic C declaration a nominal Lean type
indexed by its declaration ID.

```lean
module
import Silmaril.Prelude.CReflect.Defs
open Silmaril.CReflect

structure Entry where
  sequence : UInt64

instance : StructLike Entry := ⟨.single "sequence" UInt64⟩

example : (shapeOf Entry).variants.type (0 : Fin 1) = Entry := rfl
example : ((shapeOf Entry).fields (0 : Fin 1)).type (0 : Fin 1) = UInt64 := rfl
```

`CReflect.StructLike` supplies a low-priority one-variant `HasShape`
instance. `CReflect.UnionLike` is another name for `HasShape`. A union
provides `Shape.union variants fields`, where the field index type and
count can vary by variant. These finite contracts leave the existing
[bounded and potentially infinite layout families](layout-families.md) unchanged.

## Bind and certify storage

A `Group` proves equality with the actual record under any enclosing names.
It fixes the kind, packing, count, members in declaration order and every
present member label. The four forms of `Binding` describe the following
storage.

| Form | Semantic payload | Additional storage |
| --- | --- | --- |
| `.record` | One alternative, the entire carrier | None |
| `.union` | One direct unary or grouped product per union member | None |
| `.tagged` | The same alternatives in the second member of a struct | A separate first member for the tag |
| `.enum` | Zero fields per semantic ordinal | The code occupies the root |

`bindingOf T` uses `treeOf T`. `bindingIn abi T` uses `treeIn abi T`.
The [tree classes](layout-trees.md) tie each to its corresponding layout.
The default generally uses x86-64 Linux SysV. For a default selected from
any explicit profile, `HasBindingIn.select abi T eq` and `CTypeLikeIn.select
abi T eq` reuse the explicit witnesses when `eq : treeIn abi T = treeOf T`.
A fresh binding is required if the default tree differs.

A positional binding alone cannot certify a member type. For `CTypeLikeIn`,
capture each child's actual layout and tree instances with `Provider.explicit
abi`. For `CTypeLike`, select either `.default` child instances or one
explicit profile. Prove `agrees` against those particular dictionaries.
`Provider.matches` compares the whole resolved tree modulo display labels,
including leaf IDs, array counts, record order, packing and intrinsic
storage. The group checks the immediate member labels separately. A distinct
nominal type may describe the same tree. Declared types come from the
adapter, without inferring type identity from equal widths.

For a union, supply `ArmProviders.fields` for every arm. A `some` entry
in `ArmProviders.variant` checks the independently described arm type.
A `none` entry requires equality with the tuple of field types in declaration
order (`Unit`, the single field type, or a right-nested product). This avoids
assigning a C layout to Lean pairs. A tagged binding additionally checks the
tag provider. A tag-only binding checks the code provider. Neither assigns
integer codes to semantic ordinals or proves exhaustiveness.

## Inspect placement

For a binding `b`, `b.field v i` reports the member tree, structural index
path and root-relative byte offset. `b.variant? v` omits tag-only payloads.
`b.tag?` exposes the separate tag or code. `field_fits`, `variant_fits` and
`tag_fits` bound the full intrinsic byte range. Effective alignment divides
both the offset and the enclosing alignment. `ordered` gives nonoverlap
within one alternative. `field_layout` identifies the intrinsic layout with
that of the captured type provider.

Packing anywhere on the path conservatively reduces the guaranteed
alignment to one. It preserves inner placement, byte size and tail padding.
In the [worked examples](../../Silmaril/Prelude/CReflect/Examples.lean),
the natural sequence field starts at byte 8 on x86-64 and byte 4 on i386.
A packed one-byte tag moves the x86-64 field to byte 9, with intrinsic
alignment 8 and guaranteed alignment 1.

`b.flatten` delegates to the [lazy tree DNF](layout-trees.md). Nested
unions contribute independent choices without enumerating their Cartesian
product. A semantic singleton can thus have several physical choices.
The enclosing layout is retained for every choice. An empty union has none.

These contracts describe the selected storage. They confer no value
projection, byte representation, pointer classification, wire format or
ownership guarantee. Incomplete declarations can expose a shape without
claiming a complete layout.

```sh
lake build --wfail +Silmaril.Prelude.CReflect.Axioms
lake env leanchecker --fresh Silmaril.Prelude.CReflect.Axioms
```
