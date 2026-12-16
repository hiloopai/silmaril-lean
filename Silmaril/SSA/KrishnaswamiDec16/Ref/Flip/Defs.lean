module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Subst.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The terms of the designated action `flip` (notes/concurrent/ghost.md, "The operations")

A signature with a choice has a designated action `flip : 1 → 1 + 1` (`Sig.Flip`,
`Ref/Model.lean`).  Its kinds are fixed by two equations of types, so the argument `()` of the
action and its result, as a value of `1 + 1`, are values at an equal type.

* `Tm.castTy h v`: a value at an equal type.  Substitution and renaming go inside
  (`Tm.subst_castTy`, `Tm.ren_castTy`), and so does the denotation (`Model.val_castTy`).
* `Sig.Flip.unit`: the argument `()` of `flip`.  `Sig.Flip.scrut`: the newest variable, a result
  of `flip`, as a value of `1 + 1`: what a `case` on the result takes apart.
* `Model.val_flip_unit`, `Model.val_flip_scrut_l`, `Model.val_flip_scrut_r`: their values.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {S : Sig}

/-- A value at an equal type. -/
def Tm.castTy {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (h : A = B) (v : Tm S ε Γ A) : Tm S ε Γ B :=
  h ▸ v

theorem Tm.subst_castTy {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (h : A = B) (v : Tm S ε Γ A)
    (σ : Subst Γ Δ) : (Tm.castTy h v).subst σ = Tm.castTy h (v.subst σ) := by
  subst h
  rfl

theorem Tm.ren_castTy {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (h : A = B) (v : Tm S ε Γ A)
    (ρ : Ren Γ Δ) : (Tm.castTy h v).ren ρ = Tm.castTy h (v.ren ρ) := by
  subst h
  rfl

namespace Sig.Flip

variable (F : S.Flip)

/-- The argument `()` of `flip`. -/
def unit {Γ : Ctx S} : Tm S .pure Γ (S.esrc F.op) :=
  Tm.castTy F.src.symm .unit

/-- The newest variable, a result of `flip`, as a value of `1 + 1`. -/
def scrut {Γ : Ctx S} : Tm S .pure (S.etrg F.op :: Γ) (.sum .unit .unit) :=
  Tm.castTy F.trg (.var .z)

theorem unit_subst {Γ Δ : Ctx S} (σ : Subst Γ Δ) : (F.unit (Γ := Γ)).subst σ = F.unit := by
  rw [unit, Tm.subst_castTy]
  rfl

theorem unit_ren {Γ Δ : Ctx S} (ρ : Ren Γ Δ) : (F.unit (Γ := Γ)).ren ρ = F.unit := by
  rw [unit, Tm.ren_castTy]
  rfl

end Sig.Flip

end SSA
