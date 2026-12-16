module

import Silmaril.Prelude.ValueFamily.CStruct.Thms
import Silmaril.Prelude.ValueFamily.Layout
import Silmaril.Prelude.ValueFamily.CStruct.Index
import Silmaril.Prelude.ValueFamily.Algebra.Maps
import Silmaril.Prelude.ValueFamily.CUnion.Defs
import Silmaril.Formats.Sqlite.File.Header.Reflect.Thms

open Silmaril ValueFamily
open Formats.Sqlite.File.Header (Raw)
namespace HeaderValues

inductive View where
  | octets | numbers | page

open View

instance : FamilyClass View where
  Tag
    | .octets | .numbers => Raw.Field
    | .page => Fin 1
  type
    | .octets, f => Vector UInt8 f.width
    | .numbers, _ | .page, _ => Nat

instance : OrderedFamilyClass View where
  ordered
    | .octets | .numbers =>
      ⟨23, Raw.Field.position, Raw.Field.atPosition, Raw.Field.slots.from_to, Raw.Field.slots.to_from⟩
    | .page => ⟨1, id, id, fun _ => rfl, fun _ => rfl⟩

instance (F : View) : GetField Raw F :=
  match F with
  | .octets => ⟨fun f h => h.slot f⟩
  | .numbers => ⟨fun f h => h.value f⟩
  | .page => ⟨fun _ h => h.value .pageSize⟩

class SourceSpan (F : View) where
  span : Tag F → Span

instance : SourceSpan octets := ⟨Raw.Field.span⟩

def atOrdinal (F : View) (i : Fin (Ordered.count F)) (h : Raw) : El F (fromFin F i) :=
  h[fieldAt F i]

theorem pageSize (h : Raw) :
    SourceSpan.span (F := octets) Raw.Field.pageSize = ⟨16, 2⟩ ∧
    atOrdinal octets ⟨1, by decide⟩ h = h.slot .pageSize ∧
    atOrdinal numbers ⟨1, by decide⟩ h = atOrdinal page ⟨0, by decide⟩ h ∧
    atOrdinal page ⟨0, by decide⟩ h = h.value .pageSize := by
  fail_if_success have := (inferInstance : SourceSpan numbers)
  fail_if_success have := (inferInstance : Labels numbers)
  fail_if_success have := (inferInstance : Product Raw numbers)
  exact ⟨rfl, rfl, rfl, rfl⟩

local instance : Uniform numbers Nat := ⟨fun _ => rfl⟩

theorem numeric (abi : ScalarABI.Target) (h : Raw) :
    (CStruct.of abi numbers h)[1] = (fieldView numbers h)[1] ∧
    (CStruct.of abi numbers h)[1] = h.value .pageSize := by
  fail_if_success have : Nat := (CStruct.of abi octets h)[1]'(by decide)
  exact ⟨rfl, rfl⟩

instance : Labels octets := ⟨fun t => some t.label⟩

instance : SlotMap octets Raw.Field.slots where
  count_eq := rfl
  type_eq t := by
    change _ = Raw.Field.slots.type (Raw.Field.slots.fromFin (Raw.Field.slots.toFin t))
    rw [Raw.Field.slots.from_to]
    rfl
  label_eq t n h := by
    change _ = Raw.Field.slots.name (Raw.Field.slots.fromFin (Raw.Field.slots.toFin t))
    rw [Raw.Field.slots.from_to]
    exact (Option.some.inj h).symm

theorem index (f : Raw.Field) : SlotMap.index octets Raw.Field.slots f = f :=
  Raw.Field.slots.from_to f

local instance (abi : ScalarABI.Target) : FieldLayouts abi octets :=
  FieldLayouts.ofProviders abi octets (Raw.Field.providers abi)

local instance (abi : ScalarABI.Target) : FieldTrees abi octets ScalarABI.CScalar :=
  FieldTrees.ofProviders abi octets (Raw.Field.providers abi)

theorem rebind (abi : ScalarABI.Target) :
    Nonempty (CReflect.CTypeLikeIn abi (CStruct abi octets) ScalarABI.CScalar) ∧
    layoutOf (CStruct abi octets) = layoutIn abi Raw :=
  ⟨⟨inferInstance⟩, CStruct.layout_ofProviders abi octets (Raw.Field.providers abi)
    (Raw.Field.group abi) (CReflect.CTypeLikeIn.agrees (abi := abi) (T := Raw)).2⟩

theorem collect (abi : ScalarABI.Target) (F : View) (h : Raw) (t : Tag F) :
    (CStruct.of abi F h).get t = getField F t h := rfl

theorem choose (abi : ScalarABI.Target) (F : View) (t : Tag F) (h : Raw) :
    let entry : ValueFamily.CUnion abi F := inject F t (getField F t h)
    let right : Push F (Pair page F) := Map.of Sum.inr (fun _ => id)
    let both : ValueFamily.CUnion abi (Pair page F) := right.lift entry
    unpack (Pair page F) both = ⟨Sum.inr t, getField F t h⟩ := rfl

theorem conflict :
    letI : Labels octets := ⟨fun _ => some "magic"⟩
    ¬ SlotMap octets Raw.Field.slots := by
  intro h
  have bad : "magic" = "pageSize" := h.label_eq Raw.Field.pageSize _ rfl
  exact (by decide : "magic" ≠ "pageSize") bad

end HeaderValues
