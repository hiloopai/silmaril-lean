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

variable {Φ : Type} [HasTy Φ (Ty S.Base)] (J : InstructionModel (Ty.denote I.base) Φ I.T)
variable {n k : Nat} {β : BoundCtx (Ty S.Base) n} {δ : BoundCtx (Ty S.Base) k}
  {c : Tm Empty Φ n} {A : Ty S.Base}

private def pull (r : BoundCtx.Renaming β δ) (ρ : BoundEnv (Ty.denote I.base) δ) :
    BoundEnv (Ty.denote I.base) β :=
  fun i => r.typed i ▸ ρ (r.toFun i)

private theorem pull_up (r : BoundCtx.Renaming β δ) (ρ : BoundEnv (Ty.denote I.base) δ)
    (a : Ty.denote I.base A) : pull I (r.up A) (ρ.snoc a) = (pull I r ρ).snoc a := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

section Binders

variable {m : Type → Type} [Monad m] (M : InstructionModel (Ty.denote I.base) Φ m)
  (P : Isotope.Parallel.ParOp m) (C : Isotope.Parallel.Control .iter (Ty.denote I.base) m)
  (γ : FreeEnv (Ty.denote I.base) (.nil : Isotope.Ctx Empty _))

private theorem denote_bv_cast (i : Fin n) (h : β.get i = A) (ρ : BoundEnv (Ty.denote I.base) β) :
    Derivation.denote _ M P C (h ▸ (Derivation.bv (β := β) (i := i))) γ ρ = pure (h ▸ ρ i) := by
  cases h
  rw [Derivation.denote]

set_option backward.isDefEq.respectTransparency false in
private theorem denote_rename (d : Derivation Φ .nil β c A) (r : BoundCtx.Renaming β δ)
    (ρ : BoundEnv (Ty.denote I.base) δ) :
    (Typing.rename r d).denote _ M P C γ ρ = d.denote _ M P C γ (pull I r ρ) := by
  induction d generalizing k δ <;> simp only [Typing.rename, Derivation.denote, *, pull_up]
  exact denote_bv_cast I M P C γ _ _ _

theorem denote_lift (d : Derivation Φ .nil β c A) (ρ : BoundEnv (Ty.denote I.base) β)
    {X : Ty S.Base} (x : Ty.denote I.base X) :
    (Typing.lift d).denote _ M P C γ (ρ.snoc x) = d.denote _ M P C γ ρ :=
  denote_rename I M P C γ d (.succ β X) (ρ.snoc x)

private theorem subst_up {σ : Fin n → Tm Empty Φ k} (s : Subst (Γ := .nil) β δ σ)
    {ρ : BoundEnv (Ty.denote I.base) δ} {ξ : BoundEnv (Ty.denote I.base) β}
    (h : ∀ i, Derivation.denote _ M P C (s i) γ ρ = pure (ξ i)) (a : Ty.denote I.base A) :
    ∀ i, Derivation.denote _ M P C (s.up A i) γ (ρ.snoc a) = pure (ξ.snoc a i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact denote_bv_cast I M P C γ 0 rfl (ρ.snoc a)
  · exact (denote_rename I M P C γ (s j) (.succ δ A) _).trans (h j)

set_option backward.isDefEq.respectTransparency false in
theorem denote_bsubst (d : Derivation Φ .nil β c A)
    {σ : Fin n → Tm Empty Φ k} (s : Subst (Γ := .nil) β δ σ)
    (ρ : BoundEnv (Ty.denote I.base) δ) (ξ : BoundEnv (Ty.denote I.base) β)
    (h : ∀ i, Derivation.denote _ M P C (s i) γ ρ = pure (ξ i)) :
    Derivation.denote _ M P C (Typing.bsubst s d) γ ρ = Derivation.denote _ M P C d γ ξ := by
  induction d generalizing k δ with
  | bv => simpa only [Typing.bsubst, Derivation.denote] using h _
  | fv | unit => simp only [Typing.bsubst, Derivation.denote]
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h]
  | pair _ _ ih ik | par _ _ ih ik =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h, ik s ρ ξ h]
  | let₁ _ _ ih ik | iter _ _ ih ik =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h, fun a => ik _ _ _ (subst_up I M P C γ s h a)]
  | let₂ _ _ ih ik =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h,
      fun a b => ik _ _ _ (subst_up I M P C γ _ (subst_up I M P C γ s h a) b)]
  | case _ _ _ ih ik il =>
    simp only [Typing.bsubst, Derivation.denote, ih s ρ ξ h,
      fun a => ik _ _ _ (subst_up I M P C γ s h a), fun b => il _ _ _ (subst_up I M P C γ s h b)]

end Binders

theorem eval_bv_cast (i : Fin n) (h : β.get i = A) (ρ : BoundEnv (Ty.denote I.base) β) :
    evalWith I J (h ▸ (Derivation.bv (Φ := Φ) (Γ := .nil) (β := β) (i := i))) ρ =
      Tree.ret (h ▸ ρ i) := by
  let _ := treeMonad I
  exact denote_bv_cast I J I.sch.inter (control I) _ i h ρ

private theorem eval_rename (d : Derivation Φ .nil β c A) (r : BoundCtx.Renaming β δ)
    (ρ : BoundEnv (Ty.denote I.base) δ) :
    evalWith I J (Typing.rename r d) ρ = evalWith I J d (pull I r ρ) := by
  let _ := treeMonad I
  exact denote_rename I J I.sch.inter (control I) _ d r ρ

theorem eval_under {b : Tm Empty Φ (n + 1)} {X Y : Ty S.Base}
    (d : Derivation Φ .nil (.snoc β Y) b A) (ρ : BoundEnv (Ty.denote I.base) β)
    (x : Ty.denote I.base X) (y : Ty.denote I.base Y) :
    evalWith I J (Typing.underBinder d) ((ρ.snoc x).snoc y) = evalWith I J d (ρ.snoc y) := by
  refine (eval_rename I J d (.underBinder β X Y) _).trans ?_
  rw [BoundCtx.Renaming.underBinder, pull_up]
  rfl

theorem eval_subst (d : Derivation Φ .nil β c A)
    {σ : Fin n → Tm Empty Φ k} (s : Subst (Γ := .nil) β δ σ)
    (ρ : BoundEnv (Ty.denote I.base) δ) (ξ : BoundEnv (Ty.denote I.base) β)
    (h : ∀ i, evalWith I J (s i) ρ = Tree.ret (ξ i)) :
    evalWith I J (Typing.bsubst s d) ρ = evalWith I J d ξ := by
  let _ := treeMonad I
  exact denote_bsubst I J I.sch.inter (control I) _ d s ρ ξ h

theorem eval_inst {b : Tm Empty Φ (n + 1)} {X : Ty S.Base}
    (db : Derivation Φ .nil (.snoc β X) b A) (da : Derivation Φ .nil β c X)
    (ρ : BoundEnv (Ty.denote I.base) β) (a : Ty.denote I.base X)
    (h : evalWith I J da ρ = Tree.ret a) :
    evalWith I J (Typing.instantiate db da) ρ = evalWith I J db (ρ.snoc a) := by
  unfold Typing.instantiate
  apply eval_subst
  intro i
  exact Fin.cases h (fun j => eval_bv_cast I J j rfl ρ) i

end Silmaril.Calculi.SSABridge.Parallel.Proofs
