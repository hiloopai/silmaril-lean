# Value reflection by family and tag

[ValueFamily.Defs](../../Silmaril/Prelude/ValueFamily/Defs.lean) describes
operations on Lean values. It depends only on the general
[TypeFamily](../../Silmaril/Prelude/TypeFamily/Defs.lean) API. A descriptor
`F : Fam` selects the vocabulary `Tag F` and the payload type `El F t` at each tag.
`family F` exposes the same interpretation as a `TypeFamily`. Different keys
can share tags and interpret them differently. Different carriers can use
the same family. Descriptor, tag, payload and carrier universes are independent.

## A schema is a value

`FamilyClass Fam` describes all values of `Fam` at once. Use
`LabelsFamilyClass Fam` and `OrderedFamilyClass Fam` for uniform metadata
providers. Low-priority instances specialize these tables at each value.
A new interpretation of a descriptor needs its own matching metadata.

```lean
module
import Silmaril.Prelude.ValueFamily.Defs
open Silmaril.ValueFamily

structure Schema where
  count : Nat
  types : Fin count → Type

instance : FamilyClass Schema := ⟨fun s => Fin s.count, Schema.types⟩
instance : OrderedFamilyClass Schema := ⟨fun s => ⟨s.count, id, id, fun _ => rfl, fun _ => rfl⟩⟩
instance (s : Schema) : GetField (Tuple s) s := ⟨fun t x => x t⟩

def readAt {Fam T : Type _} [FamilyClass Fam] [OrderedFamilyClass Fam] (s : Fam)
    [GetField T s] (i : Fin (Ordered.count s)) (x : T) : El s (fromFin s i) :=
  getField s (fromFin s i) x

abbrev flags : Schema := ⟨1, fun _ => Bool⟩
abbrev words : Schema := ⟨2, fun _ => UInt32⟩
example : readAt flags (0 : Fin 1) (T := Tuple flags) (fun _ => true) = true := rfl
example : readAt words (1 : Fin 2) (T := Tuple words) (fun _ => (9 : UInt32)) = (9 : UInt32) := rfl
```

For one declaration use a singleton value such as
`Reading.FieldFamily : Descriptor Reading "field" := .mk` and
`FamilyClass.const _ Reading.FieldTag types`. It can then be passed to
the same `readAt` function. See the
[singleton and mixed-argument tests](../../Silmaril/Prelude/ValueFamily/DescriptorExamples.lean).
A nominal type key can also supply `Family F` directly, as below. This
requires no universal interpretation of all Lean types.

## Different carriers for the same fields

```lean
module
import Silmaril.Prelude.ValueFamily.Thms
open Silmaril.ValueFamily

inductive CounterField
instance : Family CounterField := ⟨Unit, fun _ => Nat⟩

instance : Intersection Nat CounterField := ⟨fun _ n => n⟩
instance : Product Nat CounterField := ⟨fun f => f (), fun _ _ => rfl, fun _ => rfl⟩

instance : Intersection (List Nat) CounterField := ⟨fun _ xs => xs.length⟩

example : projectField CounterField () [2, 3, 5] = (3 : Nat) := rfl
example : PartialProduct Nat CounterField := inferInstance
```

`GetField T F` and `getField F t x` are aliases for `Intersection T F`
and `project F t x`. The list view forgets the elements. A length cannot reconstruct the original
list. The natural-number view supports both directions.

| Operation | Required evidence |
| --- | --- |
| `projectField F t x`, `injectVariant F t a` | A single `ProjectField T F t` or `InjectVariant T F t` |
| `project F t x`, `fields F x` | `Intersection T F` projects any tag, possibly with repetition or information loss |
| `PartialProduct.assemble?` | Success gives exactly the supplied fields. Every value's fields reassemble to that value |
| `Product.assemble` | Every complete tuple is admissible, with both inverse laws |
| `inject F t a`, `pack F s` | `Union T F` supplies all constructors, allowing overlap |
| `KnownArm.recover?` | Recovers payloads at the injected tag. Other inputs are unconstrained |
| `getTag F x`, `unpack F x` | `GetTag` reports a tag. `Variant` additionally reads a payload of the reported type |

`ProjectFieldTo T F t U` and `InjectVariantFrom T F t U` allow a separate
representation `U` at one tag. Such operations need no family-wide provider.
A family-wide instance supplies the canonical per-tag operation at low
priority. To combine individual providers explicitly, use
`Intersection.ofFields` or `Union.ofVariants`. The family laws apply to the
chosen family-wide operations. Independently supplied overrides require
their own compatibility proofs.

## Find a tag or recover an arm

[Thms](../../Silmaril/Prelude/ValueFamily/Thms.lean) separates the following
guarantees.

- `KnownArm.injective` gives injectivity within one arm. Two arms can still
  store identical values. Recovery can return `none` for an empty arm.
- `CheckTag` can test one tag. Given decidable tag equality, its default
  compares against `getTag`. This only tests what the provider reports.
- `LawfulTag` proves that every injection reports its own tag. Its
  `disjoint` theorem rules out overlap between distinct tags.
- `LawfulVariant` recovers the entire tagged payload after injection.
  It supplies `LawfulTag` and, with decidable tag equality, `KnownArm`.
- `Coproduct` also reconstructs every carrier value. It supplies
  `LawfulVariant`. A tag read from storage still needs evidence relating it
  to the semantic value.

## Names, order and transport

[Metadata](../../Silmaril/Prelude/ValueFamily/Metadata.lean) keeps optional
`Labels` and possibly sparse `Positions` independent. `Ordered` supplies
a count, inverse maps to and from `Fin count`, tag equality and default
positions.
`Positions.InOrder` checks a separate position table against that order.
Use `Labels.absent` or `Positions.absent` explicitly for an unused table.

An ordered family also supplies the following weaker capabilities.

| Evidence | What is available |
| --- | --- |
| `FiniteTags F` | Mere existence of a finite enumeration |
| `Cardinality F` | Its size, without a chosen enumeration |
| `TagOrder F` | A family-specific linear order, also usable on infinite tags |
| `Positional F` | A dense inverse mapping for just the tags with positions |

`TagOrder.InOrder F` states that the selected comparison agrees with the
declaration indices. `TagOrder.induced_inOrder` proves this only for the
induced order. A custom comparison may reverse the indices.

The optional `Transport` module exposes `Ordered.equivFin` and
`Ordered.ofEquivFin`. `FiniteTags.iff_finite` connects to Mathlib's
`Finite (Tag F)`. `Cardinality.nonempty_equivFin` and
`Cardinality.ofNonemptyEquivFin` connect a count to the existence of a
bijection of that size, without selecting one.

None of the weaker capabilities alone synthesizes `Ordered F`. For example, `Fin 2 ⊕ String`
can describe two positional arguments plus keyword-only arguments. Only the
first two tags are counted by `Positional.count`. Its `index?` agrees with
the position table and returns `none` on keywords.

Combine `Named`, `Indexed`, `AtLeastOne` and `ExactlyOne` as needed.
For example, `Ordered` with `Labels` permits missing labels. Add `Named`
to require one at every tag. Display labels may repeat. `UniqueLabels`
requires uniqueness of the present labels. A `NameRef` identifies one
unambiguous name and proves agreement with its ordinal when ordered.
`Struct T F` requires a projection and at least one unique address per
field. Dense declaration positions suffice even with duplicate labels.
`Labels.ofInjective` turns agreement with an injective ordinal name table
into proofs of `Named` and `UniqueLabels`.

Weak `Intersection.reindex` and `Union.reindex` accept arbitrary tag maps
and one-way payload conversions. For reversible changes, use
[Transport](../../Silmaril/Prelude/ValueFamily/Transport.lean).
`Reindex F G` combines a tag equivalence with a payload equivalence at each
tag. Use `refl`, `trans` and `symm` for identity, composition and reversal.
It induces `tuples` and `payloads` equivalences. Compose these with
`Product.equiv` or `Coproduct.equiv`, then use the explicit `ofEquiv`
constructors. Metadata and storage agreement require separate evidence.

## Connect to C storage

[Slots](../../Silmaril/Prelude/ValueFamily/Slots.lean) links a finite family
to existing [C reflection](c-reflection.md). `SlotMap F s` checks the count,
payload types in declaration order, and every present label. `index` and
`tag` are inverse. `atTag` and `atSlot` transport the supplied dictionaries
using type equality. This bridge uses `Family.{_,0,0} F`. Tags and payloads
are small, like those of `CReflect.Slots`. Descriptor types may be larger.

In [Layout](../../Silmaril/Prelude/ValueFamily/Layout.lean), pass either
`CReflect.bindingOf T` or `CReflect.bindingIn abi T` as the binding `b`.
With the appropriate slot maps, `SlotMap.variant? F b t` locates a stored
arm and `SlotMap.field F b v t` locates a field within variant `v`.
`provider_matches` uses the binding's typed agreement proof to certify the
transported child provider. A tag-only enum has no stored arm. Placement
never identifies an active value, assigns enum integer codes, or chooses a
byte or pointer policy.

See the [consumer tests](../../Silmaril/Prelude/ValueFamily/Examples.lean)
for an invalid tuple, overlapping constructors, sparse tags, a permutation
with heterogeneous payloads, and a packed member under an arbitrary ABI.

```sh
lake build --wfail +Silmaril.Prelude.ValueFamily.Axioms
lake env leanchecker --fresh Silmaril.Prelude.ValueFamily.Axioms
```
