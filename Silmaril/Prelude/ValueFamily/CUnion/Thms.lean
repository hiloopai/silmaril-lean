module

public import Silmaril.Prelude.ValueFamily.CUnion.Layout
public import Silmaril.Prelude.ValueFamily.Thms
import Silmaril.Prelude.CUnion.Thms
import Silmaril.Prelude.CLayout.Thms
import Silmaril.Prelude.OffsetSet.Placement.Thms

/-! # Code lookup and geometry of the selected physical declaration -/

public section
namespace Silmaril.ValueFamily

universe k
variable {Fam : Type k} {A : Type} (abi : A) (F : Fam) [Family.{k,0,0} F] [Ordered F]
variable (Code : Type) [s : StoredTags F Code]

theorem StoredTags.encode_injective : Function.Injective (encode F Code) :=
  fun _ _ h => (Ordered.from_to _).symm.trans
    ((congrArg (fromFin F) (s.tags.injective h)).trans (Ordered.from_to _))

@[simp] theorem StoredTags.decode_encode [DecidableEq Code] (t : Tag F) :
    decode? F Code (encode F Code t) = some t := by
  simp [decode?, encode, fromFin, toFin, Ordered.from_to]

theorem StoredTags.decode_iff [DecidableEq Code] (c : Code) (t : Tag F) :
    decode? F Code c = some t ↔ encode F Code t = c := by
  refine ⟨?_, fun h => h ▸ decode_encode F Code t⟩
  simp only [decode?, Option.map_eq_some_iff, Silmaril.CUnion.Tags.index_iff]
  rintro ⟨j, h, rfl⟩; simpa [encode, toFin, fromFin, Ordered.to_from] using h

variable (packed payloadPacked : Bool)

@[simp] theorem TaggedUnion.decode_code [DecidableEq Code] (x : TaggedUnion abi F Code packed payloadPacked) :
    StoredTags.decode? F Code (x.code) = some (getTag F x) :=
  StoredTags.decode_encode F Code x.payload.tag

variable [l : ArmLayouts abi F]

theorem CUnion.default_eq_selected :
    layoutOf (CUnion abi F packed) = layoutIn abi (CUnion abi F packed) := rfl

@[simp] theorem CUnion.offset_zero (t : Tag F) : offset abi F t packed = 0 :=
  (placement abi F packed).union_offset _ rfl

theorem CUnion.arm_fits (t : Tag F) :
    (l.member (toFin F t)).size ≤ (placement abi F packed).size := by
  have h := (placement abi F packed).bound (toFin F t)
  rw [CLayout.Layout.union_offset _ _ rfl, Nat.zero_add] at h
  cases packed <;> simpa [placement, CLayout.effective, OffsetSet.Placement.Field.packed] using h

variable [HasLayoutIn abi Code]

theorem TaggedUnion.default_eq_selected :
    layoutOf (TaggedUnion abi F Code packed payloadPacked) =
      layoutIn abi (TaggedUnion abi F Code packed payloadPacked) := rfl

@[simp] theorem TaggedUnion.tagOffset_zero : tagOffset abi F Code packed payloadPacked = 0 := by
  let field := CLayout.effective packed (layoutIn abi Code)
  change OffsetSet.Placement.alignUp 0 field.align = 0
  exact Nat.eq_zero_of_le_zero (OffsetSet.Placement.alignUp_le field.positive le_rfl (Nat.dvd_zero _))

theorem TaggedUnion.tag_before_payload :
    let p := placement abi F Code packed payloadPacked
    p.offset 0 + (p.member 0).size ≤ p.offset 1 :=
  CLayout.Layout.ordered _ _ rfl _ (by decide)

end Silmaril.ValueFamily
