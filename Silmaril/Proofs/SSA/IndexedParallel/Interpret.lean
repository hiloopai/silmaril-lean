module

public import Silmaril.SSA.IndexedParallel.Values

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]

namespace Proofs
open LetParIter (pullBound_up)

private theorem eval_bv (M : Model P) (i : Fin n) (h : β.get i = A)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval ⟨.bv i, h ▸ .bv⟩ γ ρ = M.pure (h ▸ BoundDen.get ρ i) := by cases h; rfl

set_option backward.isDefEq.respectTransparency false in
theorem eval_rename (M : Model P) {l : Nat} {δ : BoundCtx τ l}
    (r : BoundCtx.Renaming β δ) (e : Expr P Γ β A) (γ : CtxDen Γ) (ρ : BoundDen δ) :
    M.eval (rename r e) γ ρ = M.eval e γ (LetParIter.pullBound r ρ) := by
  rcases e with ⟨_, d⟩
  unfold Model.eval rename
  induction d generalizing l with
  | fv | unit => rfl
  | bv =>
    simp only [LetParIter.Typing.rename, LetParIter.denote, LetParIter.get_pullBound]
    exact eval_bv M _ _ γ ρ
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [LetParIter.Typing.rename, LetParIter.denote, ih]
  | pair _ _ ih ik | par _ _ ih ik =>
    simp only [LetParIter.Typing.rename, LetParIter.denote, ih, ik]
  | let₁ _ _ ih ik | let₂ _ _ ih ik | iter _ _ ih ik =>
    simp only [LetParIter.Typing.rename, LetParIter.denote, ih, ik, pullBound_up]
  | case _ _ _ ih ik il =>
    simp only [LetParIter.Typing.rename, LetParIter.denote, ih, ik, il, pullBound_up]

set_option backward.isDefEq.respectTransparency false in
theorem eval_unpack (M : Model P) (X : Fin k → τ) (b : Expr P Γ (scope β X).2 B)
    (γ : CtxDen Γ) (ρ : BoundDen β) (a : TyDen (result X)) :
    M.eval (unpack β X b) γ (ρ, a) = M.eval b γ (frame β X (ρ, a)) := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero =>
    change M.eval (rename (.succ β unit) b) γ (ρ, a) = M.eval b γ ρ
    rw [eval_rename, LetParIter.pullBound_succ]
  | one => rfl
  | more k _ ih =>
    let r := BoundCtx.Renaming.underTwoBinders β (result X) (X 0) (result (Fin.tail X))
    let body := unpack (.snoc β (X 0)) (Fin.tail X) b
    let split := TypeModel.productEquiv (X 0) (result (Fin.tail X))
    change ((pure a : M.Carrier _) >>= fun v =>
      M.eval (rename r body) γ (((ρ, a), (split v).1), (split v).2)) = _
    rw [pure_bind, eval_rename, LetParIter.pullBound_underTwoBinders, frame_step]
    exact ih (Fin.tail X) b (ρ, (split a).1) (split a).2

set_option backward.isDefEq.respectTransparency false in
theorem eval_letPar (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar X e b) γ ρ =
      M.bind (M.eval (gather X e) γ ρ) (fun a => M.eval b γ (frame β X (ρ, a))) := by
  match k with
  | 0 => exact (pure_bind (m := M.Carrier) (TypeModel.unitEquiv (τ := τ) |>.symm ())
      (fun _ => M.eval b γ ρ)).symm
  | 1 => rfl
  | _+2 =>
    apply congrArg (M.bind (M.eval (gather X e) γ ρ))
    funext a
    let v := TypeModel.productEquiv (X 0) (result (Fin.tail X)) a
    exact eval_unpack M (Fin.tail X) b γ (ρ, v.1) v.2

set_option backward.isDefEq.respectTransparency false in
theorem eval_gather (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    fields X <$> M.eval (gather X e) γ ρ =
      fork M.pairing (fun i => TyDen (X i)) (fun i => M.eval (e i) γ ρ) := by
  induction k using Nat.twoStepInduction with
  | zero => exact map_pure _ _
  | one => rfl
  | more k _ ih =>
    let T := Fin.tail X
    let h := M.eval (e 0) γ ρ
    let t := M.eval (gather T (Fin.tail e)) γ ρ
    let split := TypeModel.productEquiv (X 0) (result T)
    let join := Fin.consEquiv (fun i => TyDen (X i))
    change fields X <$> (split.symm <$> M.pairing.pair h t) =
      join <$> M.pairing.pair h (fork M.pairing (fun i => TyDen (T i))
        (fun i => M.eval (Fin.tail e i) γ ρ))
    rw [← ih T (Fin.tail e)]
    have hn := M.pairing.natural id (fields T) h t
    rw [id_map] at hn
    rw [← hn, Functor.map_map, Functor.map_map]
    congr 1
    funext v
    change join (Prod.map id (fields T) (split (split.symm v))) = _
    rw [split.apply_symm_apply]

theorem eval_letPar_flat (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar X e b) γ ρ =
      (fork M.pairing (fun i => TyDen (X i)) (fun i => M.eval (e i) γ ρ) >>=
        fun xs => M.eval b γ (slots β X (ρ, xs))) := by
  rw [eval_letPar, ← eval_gather, bind_map_left]
  rfl

theorem eval_packed (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (Expr.let₁ (gather X e) (unpack β X b)) γ ρ = M.eval (letPar X e b) γ ρ := by
  rw [eval_letPar]
  exact congrArg (M.bind (M.eval (gather X e) γ ρ)) (funext (eval_unpack M X b γ ρ))

theorem sat_unpack_iff (M : Model P) (X : Fin k → τ) (a b : Expr P Γ (scope β X).2 B) :
    Sat M ⟨Γ, _, _, B, unpack β X a, unpack β X b⟩ ↔ Sat M ⟨Γ, _, _, B, a, b⟩ := by
  constructor
  · intro h γ ξ
    obtain ⟨⟨ρ, x⟩, rfl⟩ := (frame β X).surjective ξ
    exact (eval_unpack M X a γ ρ x).symm.trans ((h γ (ρ, x)).trans (eval_unpack M X b γ ρ x))
  · rintro h γ ⟨ρ, x⟩
    exact (eval_unpack M X a γ ρ x).trans ((h γ _).trans (eval_unpack M X b γ ρ x).symm)

end Proofs
end Silmaril.SSA.IndexedParallel
