module

public import Silmaril.SSA.IndexedParallel.Datatypes

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]

namespace Proofs
open IndexedProducts (sequence)

set_option backward.isDefEq.respectTransparency false in
theorem eval_serial_bind (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (γ : CtxDen Γ) (ρ : BoundDen β) {R : Type v} (t : TyDen (result X) → M.Carrier R) :
    (M.eval (serial X e) γ ρ >>= t) =
      (IndexedProducts.sequence (fun i => M.eval (e i) γ ρ) >>= fun xs => t ((fields X).symm xs)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    change (pure (TypeModel.unitEquiv.symm ()) >>= t) = _
    rw [sequence, pure_bind, pure_bind]
    rfl
  | one =>
    simp only [sequence, bind_assoc, pure_bind]
    rfl
  | more k _ ih =>
    let join := (TypeModel.productEquiv (X 0) (result (Fin.tail X))).symm
    change ((M.eval (e 0) γ ρ >>= fun a => M.eval (serial (Fin.tail X) (Fin.tail e)) γ ρ >>=
      fun b => pure (join (a, b))) >>= t) = _
    rw [sequence]
    simp only [bind_assoc, pure_bind]
    apply congrArg (M.eval (e 0) γ ρ >>= ·)
    funext a
    exact ih (Fin.tail X) (Fin.tail e) (fun b => t (join (a, b)))

theorem eval_serial (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (serial X e) γ ρ =
      (fields X).symm <$> IndexedProducts.sequence (fun i => M.eval (e i) γ ρ) := by
  simpa only [bind_pure, bind_pure_comp] using eval_serial_bind M X e γ ρ pure

set_option backward.isDefEq.respectTransparency false in
theorem eval_letTuple (M : Model P) (X : Fin k → τ) (e : Expr P Γ β (result X))
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letTuple X e b) γ ρ = (M.eval e γ ρ >>= fun a => M.eval b γ (frame β X (ρ, a))) := by
  match k with
  | 0 => exact congrArg (M.eval e γ ρ >>= ·) (funext (eval_unpack M X b γ ρ))
  | 1 => rfl
  | _+2 =>
    apply congrArg (M.eval e γ ρ >>= ·)
    funext a
    let v := TypeModel.productEquiv (X 0) (result (Fin.tail X)) a
    exact eval_unpack M (Fin.tail X) b γ (ρ, v.1) v.2

set_option backward.isDefEq.respectTransparency false in
theorem eval_tag (M : Model P) (X : Fin k → τ) (i : Fin k) (a : Expr P Γ β (X i))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (tag X i a) γ ρ = (M.eval a γ ρ >>= fun v => pure ((variants X).symm ⟨i, v⟩)) := by
  induction k using Nat.twoStepInduction with
  | zero => exact i.elim0
  | one => cases i using Fin.cases with
    | zero => exact (bind_pure _).symm
    | succ j => exact j.elim0
  | more k _ ih => cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      let S := TypeModel.coprodEquiv (X 0) (choice (Fin.tail X))
      change (M.eval (tag (Fin.tail X) j a) γ ρ >>= fun v => pure (S.symm (.inr v))) = _
      rw [ih]
      simp only [bind_assoc, pure_bind]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem variants_left (X : Fin (k + 2) → τ) (x : TyDen (choice X)) (v : TyDen (X 0))
    (h : TypeModel.coprodEquiv (X 0) (choice (Fin.tail X)) x = .inl v) :
    variants X x = ⟨0, v⟩ := by
  simp only [variants, Equiv.trans_apply]
  erw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem variants_right (X : Fin (k + 2) → τ) (x : TyDen (choice X))
    (v : TyDen (choice (Fin.tail X)))
    (h : TypeModel.coprodEquiv (X 0) (choice (Fin.tail X)) x = .inr v) :
    variants X x = ⟨(variants (Fin.tail X) v).1.succ, (variants (Fin.tail X) v).2⟩ := by
  simp only [variants, Equiv.trans_apply]
  erw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem eval_dispatch (M : Model P) (X : Fin k → τ) (e : Expr P Γ β (choice X)) (b : Arms P Γ β X B)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (dispatch X e b) γ ρ = (M.eval e γ ρ >>= fun x =>
      let y := variants X x
      M.eval (b y.1) γ (ρ, y.2)) := by
  induction k generalizing n with
  | zero =>
    apply congrArg (M.eval e γ ρ >>= ·)
    funext x
    exact (TypeModel.emptyEquiv x).elim
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      let S := TypeModel.coprodEquiv (X 0) (choice (Fin.tail X))
      apply congrArg (M.eval e γ ρ >>= ·)
      funext x
      cases h : S x with
      | inl a => rw [variants_left X x a h]; erw [h]; rfl
      | inr a => rw [variants_right X x a h]; erw [h]; rfl
    | _+2 =>
      let T := Fin.tail X
      let S := TypeModel.coprodEquiv (X 0) (choice T)
      let v : Expr P Γ (.snoc β (choice T)) (choice T) := ⟨_, LetParIter.Typing.newest⟩
      apply congrArg (M.eval e γ ρ >>= ·)
      funext x
      cases h : S x with
      | inl a => rw [variants_left X x a h]; erw [h]; rfl
      | inr a =>
        rw [variants_right X x a h]
        erw [h]
        change M.eval (dispatch T v (tailArms X b)) γ (ρ, a) = _
        rw [ih T v]
        have hv : M.eval v γ (ρ, a) = pure a := rfl
        simp only [hv, pure_bind, tailArms, eval_rename, LetParIter.pullBound_underBinder]
        rfl

theorem eval_letTuple_serial (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letTuple X (serial X e) b) γ ρ =
      (IndexedProducts.sequence (fun i => M.eval (e i) γ ρ) >>= fun xs => M.eval b γ (slots β X (ρ, xs))) := by
  rw [eval_letTuple, eval_serial_bind]
  apply congrArg (_ >>= ·)
  funext xs
  change M.eval b γ (slots β X (ρ, fields X ((fields X).symm xs))) = _
  rw [Equiv.apply_symm_apply]

theorem eval_dispatch_tag (M : Model P) (X : Fin k → τ) (i : Fin k) (a : Expr P Γ β (X i))
    (b : Arms P Γ β X B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (dispatch X (tag X i a) b) γ ρ = M.eval (a.let₁ (b i)) γ ρ := by
  rw [eval_dispatch, eval_tag, bind_assoc]
  apply congrArg (M.eval a γ ρ >>= ·)
  funext x
  rw [pure_bind, (variants X).apply_symm_apply]
  rfl

end Proofs
end Silmaril.SSA.IndexedParallel
