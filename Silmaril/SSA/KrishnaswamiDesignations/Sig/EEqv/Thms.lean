module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.EEqv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.EEqv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/EEqv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated


variable {S : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L : S.LTy}

theorem choice_subst (F : S.Flip) (e e' : ETm 𝒩 Γ L .reg) (σ : Subst Γ Δ) :
    (choice F e e').subst σ = choice F (e.subst σ) (e'.subst σ) :=
  proof_choice_subst F e e' σ

theorem choice_ren (F : S.Flip) (e e' : ETm 𝒩 Γ L .reg) (ρ : Ren Γ Δ) :
    (choice F e e').ren ρ = choice F (e.ren ρ) (e'.ren ρ) := by
  rw [← subst_ofRen, ← subst_ofRen, ← subst_ofRen, choice_subst]

end ETm

namespace EEqv

variable {𝒩 : S.ThrDes}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
  {Γ Δ : Ctx S} {L L₀ M : S.LTy} {P : S.CTy} {A B : S.Ty}

open _root_.SSA.Designated.ETm

/-- Identical terms are equal. -/
theorem of_eq {u u' : ETm 𝒩 Γ L P} (h : u = u') : EEqv Ax u u' := h ▸ .refl u

theorem equivalence :
    Equivalence (EEqv Ax (Γ := Γ) (L := L) (P := P)) :=
  ⟨EEqv.refl, EEqv.symm, EEqv.trans⟩

/-- The theory is closed under renaming. -/
theorem ren {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') (ρ : Ren Γ Δ) : EEqv Ax (u.ren ρ) (u'.ren ρ) :=
  proof_ren h ρ

/-- The theory is closed under weakening. -/
theorem wk {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') : EEqv Ax (u.wk (B := B)) u'.wk := h.ren _

/-- The theory is closed under weakening under a binder. -/
theorem wk₁ {u u' : ETm 𝒩 (A :: Γ) L P} (h : EEqv Ax u u') : EEqv Ax (u.wk₁ (C := B)) u'.wk₁ :=
  h.ren _

/-- The theory is closed under substitution of values. -/
theorem subst {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') (σ : Subst Γ Δ) :
    EEqv Ax (u.subst σ) (u'.subst σ) :=
  proof_subst h σ

/-- More axioms, more equations. -/
theorem mono
    {Ax' : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ L .reg}, Ax e e' → Ax' e e')
    {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') : EEqv Ax' u u' :=
  proof_mono hA h

/-- An axiom is an equation. -/
theorem of_ax {e e' : ETm 𝒩 Γ L .reg} (h : Ax e e') : EEqv Ax e e' := by
  simpa only [ETm.subst_id] using EEqv.ax (Subst.id Γ) h

end EEqv

/-! ## The laws of `flip` are closed under substitution -/

namespace FlipAx

variable {F : S.Flip} {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L : S.LTy}

open _root_.SSA.Designated.ETm in
/-- The four laws of `flip` are closed under substitution of values: each is for every region. -/
theorem subst {e e' : ETm 𝒩 Γ L .reg} (h : FlipAx F 𝒩 e e') (σ : Subst Γ Δ) :
    FlipAx F 𝒩 (e.subst σ) (e'.subst σ) :=
  proof_subst h σ

end FlipAx

/-! ## The relation to the equality of λ_lab -/

/-- **Two terms of λ_lab that are equal in `LEqv` are equal as erased terms**, over any axioms. -/
theorem LEqv.toE {𝒩 : S.ThrDes}
    (Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LEqv u u') :
    EEqv Ax (u.toDesignated 𝒩) (u'.toDesignated 𝒩) :=
  LEqv.proof_toE Ax h

namespace ESig

theorem hasFlipAx_ofFlip (S : Sig) (flip : S.Flip) (loc tid lck : S.Base) :
    (ofFlip S flip loc tid lck).HasFlipAx := fun h => h

end ESig

end SSA.Designated
