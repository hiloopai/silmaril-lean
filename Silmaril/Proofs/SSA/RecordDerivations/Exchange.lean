module

public import Silmaril.Proofs.SSA.RecordDerivations.Hiding

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

open Nom
variable {Y A : sig.Ty}

abbrev switch : Subst (A :: Y :: Γ) (Y :: A :: Γ) := Subst.ofRen Ren.swap

theorem switch_apply (γ : (model N).env Γ) (x : (model N).ty A) (y : (model N).ty Y) :
    (model N).substEnv switch ((γ, x), y) = ((γ, y), x) := by
  rw [switch, Model.substEnv_ofRen, Model.renEnv_swap]

theorem switch_supp (δ : (model N).env (Y :: A :: Γ)) :
    supp (𝔸 := N) ((model N).substEnv switch δ) = supp δ := by
  obtain ⟨⟨γ, x⟩, y⟩ := δ
  rw [switch_apply]
  erw [supp_cons (I := model N) (Γ := Y :: Γ) (A := A) (γ, y) x,
    supp_cons (I := model N) (Γ := A :: Γ) (A := Y) (γ, x) y,
    supp_cons (I := model N) (A := Y) γ y, supp_cons (I := model N) (A := A) γ x]
  ac_rfl

private theorem exchange {p : sig.CTy} (r : RTm (model N) (A :: Γ) l p) :
    (r.ren (Ren.wk (A := Y)).lift).subst switch = r.wk := by
  rw [← subst_ofRen, subst_subst, wk_eq_subst]
  congr 1
  funext B x
  cases x <;> simp [Subst.comp, Subst.ofRen, Tm.subst, Ren.wk, Ren.lift, switch, Ren.swap]

theorem switch_pair {p : sig.CTy} (r : RTm (model N) Γ l p) :
    ((r.wk (A := Y)).wk (A := A)).subst switch = (r.wk (A := A)).wk := by
  simp only [wk_eq_subst, subst_subst]
  congr 1
  funext B x
  simp [Subst.comp, Subst.ofRen, Tm.subst, Ren.wk, switch, Ren.swap]

theorem hide_lam {X : LTyR (model N) (Y :: Γ) l}
    {r s : RTm (model N) (A :: Γ) l .reg} {P : Assn (model N) (A :: Y :: Γ)} {φ : Fx}
    (e : Proven (.eqReg X.wk (r.ren Ren.wk.lift) (s.ren Ren.wk.lift) P)) :
    Holds X.ex (.lam r) (.lam s) (LTyR.arr A P φ).ex := by
  have f := der_subst (heapSubst N) e switch switch_supp
  change Proven (.eqReg (X.wk.substS switch) ((r.ren Ren.wk.lift).subst switch)
    ((s.ren Ren.wk.lift).subst switch) (P.substS switch)) at f
  rw [exchange, exchange] at f
  have g : Includes ((X.ex.wk (A := A)).wk (A := Y)) (X.wk.substS switch) := by
    rintro ⟨⟨γ, x⟩, y⟩ z
    rw [LTyR.substS, LTyR.at_map, switch_apply, LTyR.at_wk, LTyR.at_wk, LTyR.at_wk, LTyR.at_ex]
    exact fun _ a => ⟨y, a⟩
  have a : Proven (.eqReg X.ex.wk.wk r.wk s.wk (P.substS switch)) :=
    (f.narrowEq (sub g)).effEq (LTyR.set_set ..)
  refine .congLam (a.exEq.conseqEq ?_)
  rintro ⟨γ, x⟩ w ⟨y, h⟩
  refine ⟨y, ?_⟩
  change w ∈ P.sat ((model N).substEnv switch ((γ, x), y))
  rw [switch_apply]
  exact h

end SSA.RecordDerivations.Proofs
