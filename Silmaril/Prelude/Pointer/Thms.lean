module

public import Silmaril.Prelude.Pointer.Defs

/-! # Semantic nullability and pointer slot agreement -/

@[expose] public section
namespace Silmaril
open ScalarABI
variable {A T W P : Type}

namespace Pointer

variable [p : Pointer P]

theorem null?_eq_some (x : P) : null? P = some x ↔ address x = 0 :=
  p.word.null_iff x

theorem nullable_iff : nullable P = true ↔ ∃ x : P, address x = 0 := by
  simp only [nullable, Option.isSome_iff_exists, null?_eq_some]

theorem nonnullable_iff : nullable P = false ↔ ∀ x : P, address x ≠ 0 := by
  simp only [← Bool.not_eq_true, nullable_iff, not_exists]

theorem null?_eq_null [Null P] [LawfulNull P] : null? P = some Null.null :=
  (null?_eq_some _).2 LawfulNull.zero

instance [Null P] [LawfulNull P] : AddressWord.HasNull P :=
  ⟨Option.isSome_iff_exists.mpr ⟨Null.null, null?_eq_null⟩⟩

theorem decl_nullable : (PointerDecl.ofPointer P).nullable? = some true ↔
    ∃ x : P, address x = 0 := by
  change some (nullable P) = some true ↔ _
  rw [Option.some.injEq, nullable_iff]

theorem typed_decl_nullable [PointerTo P] : (PointerDecl.ofTyped P).nullable? = some true ↔
    ∃ x : P, address x = 0 := decl_nullable

end Pointer

theorem PointerIn.slot_width (abi : A) [ABI.Aligned abi CScalar] [Pointer P]
    [HasLayoutIn abi P] (h : PointerIn abi P) : Pointer.width P = ABI.size abi CScalar.pointer :=
  h.width_eq.trans (congrArg (·.size) h.layout_eq)

namespace TypedPtr

variable [a : AddressWord W]

theorem target : PointerTo.Target (TypedPtr T W) = T := rfl

theorem nullable : Pointer.nullable (TypedPtr T W) = a.null?.isSome := by
  change (a.null?.map mk).isSome = _
  cases a.null? <;> rfl

omit a in
theorem tree (abi : A) [ABI.Aligned abi CScalar] :
    treeIn abi (TypedPtr T W) = .leaf .pointer (ABI.field abi CScalar.pointer) := rfl

theorem fits_iff (abi : A) [ABI.Aligned abi CScalar] :
    PointerIn abi (TypedPtr T W) ↔ a.width = ABI.size abi CScalar.pointer :=
  ⟨fun h => h.width_eq, fun h => ⟨rfl, h⟩⟩

theorem default_fits_iff : PointerDefault (TypedPtr T W) ↔ a.width = 8 :=
  ⟨fun h => h.width_eq, fun h => ⟨rfl, h⟩⟩

instance (abi : A) [ABI.Aligned abi CScalar] [h : PointerWidth abi W] :
    PointerWidth abi (TypedPtr T W) := ⟨h.eq⟩

end TypedPtr

namespace NonNull

variable [Pointer P] [Null P] [Pointer.LawfulNull P]

theorem nonnullable : Pointer.nullable (NonNull P) = false := rfl

theorem target [PointerTo P] : PointerTo.Target (NonNull P) = PointerTo.Target P := rfl

instance (abi : A) [ABI.Aligned abi CScalar] [h : PointerWidth abi P] :
    PointerWidth abi (NonNull P) := ⟨h.eq⟩

end NonNull
end Silmaril
