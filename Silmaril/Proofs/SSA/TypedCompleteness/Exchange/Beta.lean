module

public import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Loose

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Exchange.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {B : sig.Ty}

private theorem assn_id (P : Assn (model N) Γ) : P.ren (Ren.id Γ) = P := by
  apply Assn.ext
  intro γ
  have e : (model N).renEnv (Ren.id Γ) γ = γ :=
    (model N).env_ext (fun _ x => (model N).var_renEnv _ _ x)
  exact congrArg P.sat e

theorem ren_id {l : sig.LTy} {p : sig.CTy} (r : RTm (model N) Γ l p) :
    r.ren (Ren.id Γ) = r := by
  induction r <;> simp only [RTm.ren, Ren.lift_id, Tm.ren_id, assn_id, *]

theorem here {r : R N Γ A} (h : Across r) : Ty r := by
  simpa only [ren_id] using h (Ren.id Γ)

private theorem substitute (t : R N (B :: Γ) A) :
    (t.ren (Ren.wk (A := B)).lift).subst₁ (.var .z) = t := by
  unfold RTm.subst₁
  rw [← BaseStructure.subst_ofRen, BaseStructure.subst_subst]
  have e : (Subst.ofRen (Ren.wk (Γ := Γ) (A := B)).lift).comp
      ((Subst.id (B :: Γ)).cons (.var .z)) = Subst.ofRen (Ren.id (B :: Γ)) := by
    funext C x
    cases x <;> simp [Subst.comp, Subst.ofRen, Tm.subst, Ren.lift, Ren.wk, Subst.cons, Subst.id, Ren.id]
  rw [e, BaseStructure.subst_ofRen, ren_id]

theorem bind_id {t : R N (B :: Γ) A} (h : Across t) :
    Eql (.app (.lam (t.ren (Ren.wk (A := B)).lift)) (.var .z)) t := by
  have e := substitute t
  have d := Der.arrBeta (appTy (h _) (.var .z)) (e.symm ▸ here h)
  rwa [e] at d

theorem drop_unit {t : R N Γ A} (h : Across t) : Eql (.app (.lam t.wk) .unit) t := by
  have e : t.wk.subst₁ .unit = t := by
    unfold RTm.subst₁
    rw [BaseStructure.wk_eq_subst, BaseStructure.subst_subst]
    have eq : (Subst.ofRen (Ren.wk (Γ := Γ) (A := .unit))).comp
        ((Subst.id Γ).cons .unit) = Subst.ofRen (Ren.id Γ) := by
      funext C x
      simp [Subst.comp, Subst.ofRen, Tm.subst, Ren.wk, Subst.cons, Subst.id, Ren.id]
    rw [eq, BaseStructure.subst_ofRen, ren_id]
  have d := Der.arrBeta (appTy (h Ren.wk) .unit) (e.symm ▸ here h)
  rwa [e] at d

end SSA.TypedCompleteness.Exchange.Proofs
