module

public import Silmaril.Calculi.SSABridge.Reflection.Coherence
public import Silmaril.Calculi.SSABridge.Image.Thms

/-! # Choosing representatives at a specified source interface -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open Isotope LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty}
  {a b c : Tm Empty (Op S) Γ.length} {T U W : Ty S.Base}

/-- Witness one derivation in the original theory with the specified erasures. -/
def Lift (Γ : SSA.Ctx S) (a b : Tm Empty (Op S) Γ.length) (A : S.Ty) : Prop :=
  ∃ x y : SSA.Tm S .imp Γ A, SSA.Eqv x y ∧ toIter x = a ∧ toIter y = b

theorem lift_of {x y : SSA.Tm S .imp Γ A} (h : SSA.Eqv x y)
    (hx : toIter x = a) (hy : toIter y = b) : Lift Γ a b A := ⟨x, y, h, hx, hy⟩

theorem Lift.eqv {x y : SSA.Tm S .imp Γ A} (h : Lift Γ a b A)
    (hx : toIter x = a) (hy : toIter y = b) : SSA.Eqv x y := by
  obtain ⟨_, _, e, h₁, h₂⟩ := h
  exact (eqv_of_code_eq (hx.trans h₁.symm)).trans (e.trans (eqv_of_code_eq (h₂.trans hy.symm)))

theorem Lift.symm (h : Lift Γ a b A) : Lift Γ b a A :=
  let ⟨_, _, e, hx, hy⟩ := h
  lift_of e.symm hy hx

theorem Lift.trans (h : Lift Γ a b A) (k : Lift Γ b c A) : Lift Γ a c A :=
  let ⟨_, _, e, hx, hy⟩ := h
  let ⟨_, _, e', hy', hz⟩ := k
  lift_of (e.trans ((eqv_of_code_eq (hy.trans hy'.symm)).trans e')) hx hz

theorem rep (h : HasType (Op S) .nil (context Γ) a T) :
    ∃ x : SSA.Tm S .imp Γ (sourceType T), toIter x = a :=
  (toIter_image _).mpr (by rwa [typeCode_sourceType])

theorem rep₁ {a : Tm Empty (Op S) (Γ.length + 1)}
    (h : HasType (Op S) .nil ((context Γ).snoc U) a T) :
    ∃ x : SSA.Tm S .imp (sourceType U :: Γ) (sourceType T), toIter x = a :=
  rep (Γ := sourceType U :: Γ) (by rwa [context, typeCode_sourceType])

theorem rep₂ {a : Tm Empty (Op S) (Γ.length + 2)}
    (h : HasType (Op S) .nil (((context Γ).snoc U).snoc W) a T) :
    ∃ x : SSA.Tm S .imp (sourceType W :: sourceType U :: Γ) (sourceType T), toIter x = a :=
  rep₁ (Γ := sourceType U :: Γ) (by rwa [context, typeCode_sourceType])

end Silmaril.Calculi.SSABridge.Proofs.Reflection
