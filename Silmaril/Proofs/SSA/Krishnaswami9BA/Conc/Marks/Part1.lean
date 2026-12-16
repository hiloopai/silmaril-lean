module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Marks.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Marks.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

variable {S : Sig}

theorem Subst.proof_pair_comp_lift {Γ Δ : Ctx S} {A B : S.Ty} (σ : Subst Γ Δ) :
    (Subst.pair (A := A) (B := B)).comp σ.lift.lift = σ.lift.comp Subst.pair := by
  simp only [Subst.pair, Subst.cons_comp, Subst.lift_comp_cons]
  congr 1
  · funext C x
    show ((σ x).wk.wk : Tm S .pure (B :: A :: Δ) C).up = (σ x).subst Subst.wk₂
    rw [Tm.up_pure, ← Tm.subst_wk_eq, ← Tm.subst_wk_eq, Tm.subst_subst]
    congr 1
    funext D y
    simp [Subst.comp, Subst.wk, Subst.wk₂, Tm.subst]
  · simp [Tm.subst, Subst.lift]
    rfl

theorem Tm.proof_lg_ofAll {ε : Eff} {Γ : Ctx S} {A : S.Ty} (v : Tm S ε Γ A) : (Tm.ofAll v).lg = v := by
  rw [Tm.lg, Tm.ofAll, ren_ren]
  have e : (Comp.allIn Γ).comp (Comp.all9BA Γ).incl = Ren.id Γ := by
    funext B x
    exact Comp.incl_allIn Γ x
  rw [e, ren_id]

section OfAll

variable {Γ Δ : Ctx S} {A B : S.Ty} {ε : Eff}

@[local simp] theorem MRen.proof_ofAll_all (ρ : Ren Γ Δ) : (MRen.ofAll ρ).all = ρ := rfl

theorem Tm.proof_ofAll_ren (v : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    Tm.ofAll (v.ren ρ) = (Tm.ofAll v).ren (MRen.ofAll ρ).val := by
  rw [Tm.ofAll, Tm.ofAll, ren_ren, ren_ren]
  congr 1
  funext B x
  show Comp.allIn Δ (ρ x) = Comp.allIn Δ (ρ ((Comp.all9BA Γ).incl (Comp.allIn Γ x)))
  rw [Comp.incl_allIn]

theorem MRen.proof_ofAll_lift (ρ : Ren Γ Δ) :
    (MRen.ofAll ρ).liftC (A := A) = MRen.ofAll ρ.lift :=
  MRen.ext' rfl (by
    funext B x
    cases x with
    | z => rfl
    | s x => rfl)

end OfAll

end SSA
