module

public import Silmaril.Semantics.MaurerMachine.Comparison.Thms

/-! Padding a computer with one fresh read-only cell. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerMachine.Computer

open CategoryTheory
universe u

variable (C : Computer.{u}) (b : C.B)

/-- `some m` retains the original address. `none` always contains `b`. -/
def paddedStates : Set (Option C.M → C.B) :=
  {s | s ∘ some ∈ C.S ∧ s none = b}

def padState : C.State ≃ ↥(C.paddedStates b) where
  toFun s := ⟨fun i => i.elim b s.val, s.property, rfl⟩
  invFun s := ⟨s.val ∘ some, s.property.1⟩
  left_inv _ := rfl
  right_inv s := Subtype.ext (funext fun i => by cases i; exact s.property.2.symm; rfl)

/-- Transport the operation set by conjugation along `padState`. -/
def padded : Computer.{u} where
  M := Option C.M
  B := C.B
  S := C.paddedStates b
  O := ((C.padState b).arrowCongr (C.padState b)).symm ⁻¹' C.O
  base_nontrivial := C.base_nontrivial
  splice s t v h :=
    ⟨C.splice ((C.padState b).symm s) ((C.padState b).symm t) _ (fun m => h (some m)),
      (h none).elim (fun e => e.trans s.property.2) (fun e => e.trans t.property.2)⟩
  finiteDiff s t := by
    apply ((C.finiteDiff ((C.padState b).symm s) ((C.padState b).symm t)).image some).subset
    rintro (_ | m) h
    · exact (h (s.property.2.trans t.property.2.symm)).elim
    · exact ⟨m, h, rfl⟩

def padOp : C.Op ≃ (C.padded b).Op :=
  ((C.padState b).arrowCongr (C.padState b)).subtypeEquiv
    (fun _ => Iff.rfl)

/-- The isomorphism is in the semantic category. Its objects have different
memory types. -/
def padIso : C ≅ C.padded b where
  hom := ⟨C.padState b, C.padOp b, fun _ _ => rfl⟩
  inv := ⟨(C.padState b).symm, (C.padOp b).symm, fun o s =>
    congrArg (fun x => (C.padState b).symm (o.val x)) ((C.padState b).apply_symm_apply s).symm⟩
  hom_inv_id := Hom.ext (funext (C.padState b).symm_apply_apply) (funext (C.padOp b).symm_apply_apply)
  inv_hom_id := Hom.ext (funext (C.padState b).apply_symm_apply) (funext (C.padOp b).apply_symm_apply)

/-- A named machine for any computer, even on empty memory. -/
noncomputable def extend : Machine.{u} :=
  (C.padded (C.defaultEncoding false)).nameAll
    ⟨C.defaultEncoding, none, fun s => ⟨false, s.property.2⟩⟩

end Silmaril.Semantics.MaurerMachine.Computer
