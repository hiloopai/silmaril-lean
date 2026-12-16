# C records over field families

Use `Silmaril.ValueFamily.CStruct abi F` to collect exactly one value
of `El F t` for each tag `t`. Its `get` field is a dependent function.
The ABI and packing policy index the carrier. They do not change its
values. The optional final argument `packed` defaults to `false`.

| Import under `Silmaril.Prelude.ValueFamily` | Additional operations |
| --- | --- |
| [CStruct.Defs](../../Silmaril/Prelude/ValueFamily/CStruct/Defs.lean) | Project, assemble and convert values |
| [CStruct.Index](../../Silmaril/Prelude/ValueFamily/CStruct/Index.lean) | Index by a typed key or a bounded ordinal |
| [CStruct.Layout](../../Silmaril/Prelude/ValueFamily/CStruct/Layout.lean) | Compute ordered placement and offsets |
| [CStruct.Reflect](../../Silmaril/Prelude/ValueFamily/CStruct/Reflect.lean) | Select typed C trees, slots and providers |
| [CStruct.Thms](../../Silmaril/Prelude/ValueFamily/CStruct/Thms.lean) | Compare placement with an existing record |
| [CStruct.Pair](../../Silmaril/Prelude/ValueFamily/CStruct/Pair.lean) | Join and split values across concatenated families |

## Choose the strength of the value interface

With only `[Intersection T F]`, `CStruct.of abi F x` collects the
projections of `x : T`. The tuple can omit information from the
source. With a lawful `[Product T F]`, `CStruct.iso abi F T`
additionally reconstructs the source, with both inverse laws.
`LayoutIso T (CStruct abi F)` is inferable in this case.
A partial product cannot justify this total inverse.

The wrapper itself always supports `GetField` (`Intersection`), `ProjectField`
and `Product`. It needs no ABI geometry, labels, order or byte codec
for these operations. A family pullback can therefore use `Pull.lift`
on the wrapper, even when the two layouts differ.

## Index a record

Import `CStruct.Index` for `x[fieldKey F t]` with result type `El F t`.
If `[Ordered F]` and `[Uniform F α]` hold, `x[i]` also works for a
numeric ordinal. It selects the tag `fromFin F i` in declaration
order. The wrapper fixes the family, so no local `GetElem` instance
is needed. This import works without field layouts or labels.

```lean
module
import Silmaril.Prelude.ValueFamily.CStruct.Index

open Silmaril.ValueFamily

example {Fam : Type _} {A α : Type} {abi : A} (F : Fam) [Family.{_,0,0} F]
    [Ordered F] [Uniform F α] (x : CStruct abi F) (i : Fin (Ordered.count F)) :
    HEq x[i] (x.get (fromFin F i)) := CStruct.getElem_eq_get x i.val i.isLt
```

For a natural number use `x[i]'h` with `h : i < Ordered.count F` if
Lean cannot infer the bound, or `x[i]?` for a runtime check.

## Use a descriptor value

`F` can be a value of any descriptor type `Fam`. A `FamilyClass Fam`
chooses both the tag type and the type of each field from that value.
`OrderedFamilyClass Fam` and `LabelsFamilyClass Fam` supply uniform
order and labels. Per-value instances and nominal family keys work too.
The C reflection interface uses tags and fields in `Type`.

The [format example](../../Silmaril/Prelude/ValueFamily/CStruct/Descriptors.lean)
uses one byte or a runtime number of 32-bit words. Word tags have type
`Fin n`. Tag zero names the low word, which is stored last.

```lean
module
import Silmaril.Prelude.ValueFamily.CStruct.Descriptors

open Silmaril ValueFamily CStruct.Descriptors

example (f : Format) (x : CStruct sysv f) (t : Tag f) : El f t :=
  getField f t x

example : CStruct.offset sysv (Format.words 3) (0 : Fin 3) = 8 := by decide +kernel

example (n : Nat) :
    CReflect.CTypeLike (CStruct sysv (Pair Format.byte (Format.words n))) ScalarABI.CScalar :=
  inferInstance
```

## Select geometry

`[Ordered F]` and `[FieldLayouts abi F]` give `CStruct.placement abi F`
and `CStruct.offset abi F t`. A pointwise instance for
`(t : Tag F) → HasLayoutIn abi (El F t)` suffices. For heterogeneous
fields, tabulate the dictionaries by tag. Add `[FieldTrees abi F ι]`
for trees certified against those **same** dictionaries.

The default uses the ABI recorded on the wrapper. The explicit instance
is for that same ABI. For a different profile, convert to a wrapper
indexed by the new ABI and supply its field layouts. A nested wrapper
must also support its enclosing profile. Packing affects only immediate
members. A packed record can contain a natural record with internal or
tail padding.

`[Labels F]` and `[Ordered F]` yield `orderedSlots F` with the original
tag type as its index. `label? F t` distinguishes absent labels from
present empty strings. For C display only, an absent label becomes
`#` followed by its ordinal. These display names can collide. Use
tags, certified indices or a unique label for addressing.

## Reuse a selected record

For a reflected record, let `s` be its field slots and
`ps : CReflect.FieldProviders (.explicit abi) ι s` the actual
`CTypeLikeIn.providers` table. A `SlotMap F s` certifies type, ordinal
and optional label agreement. Select the two dictionaries together.

```lean
module
import Silmaril.Prelude.ValueFamily.CStruct.Thms

open Silmaril ValueFamily CReflect

example {Fam : Type _} {A ι : Type} (abi : A) (F : Fam) [Family.{_,0,0} F]
    [Ordered F] [Labels F] (s : Slots) [SlotMap F s]
    (ps : FieldProviders (.explicit abi) ι s) (t : Tag F) :
    letI := FieldLayouts.ofProviders abi F ps
    letI := FieldTrees.ofProviders abi F ps
    fieldProvider abi F t = SlotMap.atProvider F ps t :=
  fieldProvider_ofProviders abi F ps t
```

For a record group `g`, the second component of the record’s typed
agreement proves `∀ i, (ps i).matches (g.member i)`. With the group’s
own packing flag, `placement_ofProviders` recovers the entire ordered
placement. `layout_ofProviders`, `offset_ofProviders` and
`member_ofProviders` specialize the result. For independently selected
layouts, `placement_eq` requires actual member geometry agreement.

## Flatten values and recompute placement

`Pair F G` orders all left fields before the right fields.
`CStruct.pairIso abi F G` joins two values and splits the result with
two inverse laws. Each record can select its own packing policy.
A value isomorphism supplies no byte encoding, layout equality or
permission to reinterpret memory.

Both `Pair Nil F` and `Pair F Nil` preserve the leaf vocabulary of
`F`, even when the empty side is a nested pair of units. `EmptyTags`
proves there is no field on that side. A record made entirely of
units defaults to `ScalarABI.CScalar`. To select a different vocabulary
for such a record, use `letI := FieldTrees.empty abi (Pair Nil Nil) ι`.
Two nonempty sides still need trees in the same vocabulary.
An ordinary local `FieldTrees abi (Pair F G) ι` instance takes
precedence over these derived providers, including when it changes
only the leaf IDs within the same vocabulary.

The [padding example](../../Silmaril/Prelude/ValueFamily/CStruct/Examples.lean)
uses a header with a 32-bit number and an 8-bit flag, followed by a
one-byte mode. On x86-64 System V the natural header occupies 8 bytes,
including 3 bytes of tail padding.

| Representation | Mode offset | Total size |
| --- | ---: | ---: |
| Natural nested records | 8 | 12 |
| Natural flat record | 5 | 8 |
| Packed flat record | 5 | 6 |

## Check the proofs

```sh
lake build --wfail +Silmaril.Prelude.ValueFamily.CStruct.Axioms
lake env leanchecker --fresh Silmaril.Prelude.ValueFamily.CStruct.Axioms
```
