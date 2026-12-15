module

public import Silmaril.Calculi.SSABridge.Trees.Defs

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open Isotope (BoundCtx)
open Isotope.Semantics Isotope.LetParIter
open Isotope.Parallel (Derivation)
open SSA (Tree)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)

variable {n k : Nat} {β : BoundCtx (Ty S.Base) n} {δ : BoundCtx (Ty S.Base) k}
  {c : Code S n} {A : Ty S.Base}

private def pull (r : BoundCtx.Renaming β δ) (ρ : BoundEnv (Ty.denote I.base) δ) :
    BoundEnv (Ty.denote I.base) β :=
  fun i => r.typed i ▸ ρ (r.toFun i)

private theorem pull_up (r : BoundCtx.Renaming β δ) (ρ : BoundEnv (Ty.denote I.base) δ)
    (a : Ty.denote I.base A) : pull I (r.up A) (ρ.snoc a) = (pull I r ρ).snoc a := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem eval_bv_cast (i : Fin n) (h : β.get i = A) (ρ : BoundEnv (Ty.denote I.base) β) :
    evaluate I (h ▸ (Derivation.bv (Φ := Op S) (Γ := .nil) (β := β) (i := i))) ρ =
      Tree.ret (h ▸ ρ i) := by
  cases h
  rw [evaluate, Derivation.denote]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem eval_rename (d : Derivation (Op S) .nil β c A) (r : BoundCtx.Renaming β δ)
    (ρ : BoundEnv (Ty.denote I.base) δ) :
    evaluate I (Typing.rename r d) ρ = evaluate I d (pull I r ρ) := by
  unfold evaluate
  induction d generalizing k δ <;> simp only [Typing.rename, Derivation.denote, *, pull_up]
  exact eval_bv_cast I _ _ _

theorem eval_under {b : Code S (n + 1)} {X Y : Ty S.Base}
    (d : Derivation (Op S) .nil (.snoc β Y) b A) (ρ : BoundEnv (Ty.denote I.base) β)
    (x : Ty.denote I.base X) (y : Ty.denote I.base Y) :
    evaluate I (Typing.underBinder d) ((ρ.snoc x).snoc y) = evaluate I d (ρ.snoc y) := by
  refine (eval_rename I d (.underBinder β X Y) _).trans ?_
  rw [BoundCtx.Renaming.underBinder, pull_up]
  rfl

private theorem subst_up {σ : Fin n → Code S k} (s : Subst (Γ := .nil) β δ σ)
    {ρ : BoundEnv (Ty.denote I.base) δ} {ξ : BoundEnv (Ty.denote I.base) β}
    (h : ∀ i, evaluate I (s i) ρ = Tree.ret (ξ i)) (a : Ty.denote I.base A) :
    ∀ i, evaluate I (s.up A i) (ρ.snoc a) = Tree.ret (ξ.snoc a i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact eval_bv_cast I 0 rfl _
  · exact (eval_rename I (s j) (.succ δ A) _).trans (h j)

set_option backward.isDefEq.respectTransparency false in
private theorem eval_subst (d : Derivation (Op S) .nil β c A)
    {σ : Fin n → Code S k} (s : Subst (Γ := .nil) β δ σ)
    (ρ : BoundEnv (Ty.denote I.base) δ) (ξ : BoundEnv (Ty.denote I.base) β)
    (h : ∀ i, evaluate I (s i) ρ = Tree.ret (ξ i)) :
    evaluate I (Typing.bsubst s d) ρ = evaluate I d ξ := by
  unfold evaluate
  induction d generalizing k δ with
  | bv => exact (h _).trans (eval_bv_cast I _ rfl _).symm
  | fv | unit => simp only [Typing.bsubst, Derivation.denote]
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h]
  | pair _ _ ih ik | par _ _ ih ik =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h, ik s ρ ξ h]
  | let₁ _ _ ih ik | iter _ _ ih ik =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h, fun a => ik _ _ _ (subst_up I s h a)]
  | let₂ _ _ ih ik =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h,
      fun a b => ik _ _ _ (subst_up I _ (subst_up I s h a) b)]
  | case _ _ _ ih ik il =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h,
      fun a => ik _ _ _ (subst_up I s h a), fun b => il _ _ _ (subst_up I s h b)]

theorem eval_inst {b : Code S (n + 1)} {X : Ty S.Base}
    (db : Derivation (Op S) .nil (.snoc β X) b A) (da : Derivation (Op S) .nil β c X)
    (ρ : BoundEnv (Ty.denote I.base) β) (a : Ty.denote I.base X)
    (h : evaluate I da ρ = Tree.ret a) :
    evaluate I (Typing.instantiate db da) ρ = evaluate I db (ρ.snoc a) := by
  unfold Typing.instantiate
  apply eval_subst
  intro i
  exact Fin.cases h (fun j => eval_bv_cast I j rfl ρ) i

end Silmaril.Calculi.SSABridge.Parallel.Proofs
