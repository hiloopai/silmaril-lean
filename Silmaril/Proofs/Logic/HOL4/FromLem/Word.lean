module

public import Silmaril.Logic.HOL4.FromLem.Word.Defs

public section

/-! # Bit-vector representation of the finite Cartesian carrier -/

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Word

open Silmaril.Logic Lem HOL4 HOL4.FromLem.Word

variable {O : TypeOps} (H : Families O)

theorem bits_injective (k : Nat) : Function.Injective (bits H k) := by
  intro x y h
  have e := (Equiv.cast (word_carrier H k).symm).injective h
  apply BitVec.eq_of_getLsbD_eq
  intro j lt
  simpa only [Equiv.apply_symm_apply] using congrFun e ((ord H k).symm ⟨j, lt⟩)

theorem bits_fromBits (k : Nat) (y : Value (families H) (wordTy O k)) : bits H k (fromBits H k y) = y := by
  unfold bits
  apply (Equiv.eq_symm_apply _).mp
  funext i
  simp only [fromBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
variable (δ : Core.TyEnv 0)

theorem carrier (w : Width) :
    @Core.Val _ d.development.world.types δ w.ty = BitVec (2 ^ w.level) := by
  rw [d.development.files.extension.types_eq]
  change @Core.Val _ d.prepared.types _ _ = _
  rw [← d.prepared.words.eq_types d.prepared.scalars]
  cases w <;> rfl

end Silmaril.Proofs.Logic.HOL4.FromLem.Word
