# Combine field families and lift maps

[Value reflection](value-families.md) associates a tag type and a payload type
at each tag with a family key. The algebra takes descriptors from arbitrary
domains and works with tags and payload types in `Type`. It requires no ABI,
storage tree or codec.

## Read a column in two representations

```lean
module
import Silmaril.Prelude.ValueFamily.Algebra.Maps

open Silmaril.ValueFamily

abbrev Column (A : Type) : Descriptor A "column" := .mk
instance (A : Type) : FamilyClass (Descriptor A "column") := .const _ Unit (fun _ => A)

abbrev Number := Column UInt32
abbrev Display := Pair Number (Column String)

def format : Pull Display Number where
  run
    | .inl _ => ⟨(), id⟩
    | .inr _ => ⟨(), fun (n : UInt32) => toString n⟩

def read (n : UInt32) : UInt32 × String :=
  let parts := Pair.split (pull format (fun _ => n))
  (parts.1 (), parts.2 ())

example (n : UInt32) : read n = (n, toString n) := rfl
```

Both columns use `Unit` tags. Their family keys select different payloads.
This map reads one input column twice. Neither key needs names or a finite
enumeration.

## Concatenation

[Algebra.Defs](../../Silmaril/Prelude/ValueFamily/Algebra/Defs.lean) imports
only the core definitions. `Tag (Pair F G)` reduces to `Tag F ⊕ Tag G`.
At `.inl s` the payload type reduces to `El F s`, and at `.inr t` to
`El G t`. `Pair.split` and `Pair.join` are inverses on complete tuples.
The unit key `Nil` has no tags.

`Pair F G` is the sole value of `PairKey F G`. A generic consumer can
require `FamilyClass`, `LabelsFamilyClass` and `OrderedFamilyClass` on
that descriptor type. The inputs need only the corresponding per-key
instances. No uniform interpretation of all Lean types is needed.

When both sides have `Labels`, the pair copies the optional labels verbatim.
Equal labels leave the two tags distinct. Uniqueness requires a separate
proof. When both have `Ordered`, the left ordinals stay fixed and the right
ordinals start at `Ordered.count F`. This orders all declarations. It makes
no claim about external, possibly sparse indices. Concatenation of field
values also makes no claim about physical packing or offsets.

### Number only the positional subset

[Algebra.Metadata](../../Silmaril/Prelude/ValueFamily/Algebra/Metadata.lean)
lifts `Cardinality` and `FiniteTags` from the components without choosing a
declaration order. If both families have dense positional subsets, opt in
to their concatenation with `Pair.positions F G` and its inverse laws in
`Pair.positional F G`. Neither is a global instance.

`Pair.position_left` preserves each left index. `Pair.position_right` shifts
each present right index by `Positional.count F`. Unnumbered tags stay
unnumbered. For example, if the left side has two declarations and only
one is positional, the first right field can have declaration ordinal 2
and positional index 1. With canonical positions on both inputs,
`Pair.positions_inOrder` proves agreement with the complete order.

## Choose the direction of the fibre functions

For a tag map `r : Tag F → Tag G`, use `Map.of r convert` or provide
`run` by cases as above. In both directions `g.comp f` visits tags through
`f` and then `g`.

| Map | Function at source tag `s` | Action on values |
| --- | --- | --- |
| `Push F G` | `El F s → El G (r s)` | `push f : Payload F → Payload G` |
| `Pull F G` | `El G (r s) → El F s` | `pull f : Tuple G → Tuple F` |

[Algebra.Maps](../../Silmaril/Prelude/ValueFamily/Algebra/Maps.lean) proves
the identity and composition laws. The tuple action reverses composition.
A push can merge arms. Neither direction alone supplies the other.

- `Pull.view` reindexes an intersection. `Pull.lift` reads an intersection
  over `G` and assembles a product over `F`.
- `Push.view` reindexes injections. `Push.lift` unpacks a variant over
  `F` and injects into a union over `G`. Intermediate lawful recovery
  suffices for composition. The identity law on a carrier uses a coproduct.

The views use core reflection directly and install no global instances.
[Algebra.Equiv](../../Silmaril/Prelude/ValueFamily/Algebra/Equiv.lean)
exposes `Pair.tupleEquiv`, `Pair.payloadEquiv` and both maps from a core
`Reindex`. Its push agrees with `payloads` and its pull with `tuples.symm`.
Both conversions send `Reindex.refl` to `Map.id` and `e.trans f` to
the composition of the corresponding maps.

## Require structural agreement

[Algebra.Thms](../../Silmaril/Prelude/ValueFamily/Algebra/Thms.lean) defines
two independent conditions on a map. `KeepsLabels` compares optional labels,
including their absence. `KeepsOrder` requires equal declaration counts and
equal numeric ordinals. Equal counts keep the right offset stable under
`Map.pair`. `KeepsOrder.tag_eq` identifies the target tag via its ordinal.
Both conditions compose and hold componentwise under pairing.

The optional [Algebra.Category](../../Silmaril/Prelude/ValueFamily/Algebra/Category.lean)
imports Mathlib category theory and uses descriptor domains in `Type`.
`Obj d l o` bundles a family with labels
when `l` holds and declaration order when `o` holds. Its arrows must
preserve the selected metadata. `Obj.plain` and `Map.asPlain` impose no
requirements. `Obj.fields` and `Map.asFields` require both. Neither condition
requires invertibility of the fibre functions.

`Obj.forget` is faithful. `Obj.payloadFunctor` acts on the push category
and `Obj.tupleFunctor` on the opposite pull category. Both categories have
tensor `Pair`, unit `Nil`, natural associator and unitors, with the pentagon
and triangle laws. A permutation exchanging the two inputs generally changes
declaration order.

## Verify

The [clients](../../Silmaril/Prelude/ValueFamily/Algebra/Examples.lean)
exercise colliding names, repeated selection, overlapping injection and both
functors. The mixed argument example pairs one positional argument with
arbitrarily many possible keywords. Its explicit `Positions` assigns a
number only to the left arm. It has `ExactlyOne` and needs no `Ordered`
instance for the whole family.

Run from the repository root.

```sh
lake build --wfail +Silmaril.Prelude.ValueFamily.Algebra.Axioms
lake env leanchecker --fresh Silmaril.Prelude.ValueFamily.Algebra.Axioms
```
