module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Marks.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Marks.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

variable {S : Sig}

section OfAll

variable {Γ Δ : Ctx S} {A B : S.Ty} {ε : Eff}

theorem Tm.proof_ofAll_subst (v : Tm S ε Γ A) (σ : Subst Γ Δ) :
    Tm.ofAll (v.subst σ) = (Tm.ofAll v).subst (MSubst.ofAll σ).val := by
  rw [Tm.ofAll, Tm.ofAll, ren_subst, subst_ren]
  congr 1
  funext B x
  show (σ x).ren (Comp.allIn Δ) = (σ ((Comp.all9BA Γ).incl (Comp.allIn Γ x))).ren (Comp.allIn Δ)
  rw [Comp.incl_allIn]

theorem MSubst.proof_ofAll_lift (σ : Subst Γ Δ) :
    (MSubst.ofAll σ).liftC (A := A) = MSubst.ofAll σ.lift :=
  MSubst.ext' rfl (by
    funext B x
    cases x with
    | z => rfl
    | s x =>
      show ((σ ((Comp.all9BA Γ).incl x)).ren (Comp.allIn Δ)).ren Ren.wk =
        ((σ ((Comp.all9BA Γ).incl x)).ren Ren.wk).ren (Comp.allIn Δ).lift
      rw [Tm.ren_ren, Tm.ren_ren]
      rfl)

theorem MSubst.proof_ofAll_cons (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    MSubst.ofAll (σ.cons v) = (MSubst.ofAll σ).consC (Tm.ofAll v) :=
  MSubst.ext' (congrArg σ.cons (Tm.lg_ofAll v).symm) (by
    funext B x
    cases x with
    | z => rfl
    | s x => rfl)

theorem MSubst.proof_ofAll_pair :
    MSubst.ofAll (Subst.pair (Γ := Γ) (A := A) (B := B)) = MSubst.pair (c := Comp.all9BA Γ) :=
  MSubst.ext' rfl (by
    funext C x
    cases x with
    | z => rfl
    | s x => exact congrArg (fun y => Tm.var (Var.s (Var.s y))) (Comp.allIn_incl Γ x))

end OfAll

end SSA
