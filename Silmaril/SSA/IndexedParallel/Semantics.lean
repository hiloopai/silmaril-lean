module

public import Silmaril.SSA.IndexedParallel.Values

public import Silmaril.SSA.IndexedParallel.Equations
import Silmaril.Proofs.SSA.IndexedParallel.Interpret

/-! # Native, shared and flat interpretations of the parallel binder -/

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

theorem eval_rename (M : Model P) {l : Nat} {δ : BoundCtx τ l}
    (r : BoundCtx.Renaming β δ) (e : Expr P Γ β A) (γ : CtxDen Γ) (ρ : BoundDen δ) :
    M.eval (rename r e) γ ρ = M.eval e γ (LetParIter.pullBound r ρ) :=
  Proofs.eval_rename M r e γ ρ

theorem eval_unpack (M : Model P) (X : Fin k → τ) (b : Expr P Γ (scope β X).2 B)
    (γ : CtxDen Γ) (ρ : BoundDen β) (a : TyDen (result X)) :
    M.eval (unpack β X b) γ (ρ, a) = M.eval b γ (frame β X (ρ, a)) :=
  Proofs.eval_unpack M X b γ ρ a

theorem eval_gather (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    fields X <$> M.eval (gather X e) γ ρ =
      fork M.pairing (fun i => TyDen (X i)) (fun i => M.eval (e i) γ ρ) :=
  Proofs.eval_gather M X e γ ρ

theorem eval_letPar (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar X e b) γ ρ =
      M.bind (M.eval (gather X e) γ ρ) (fun a => M.eval b γ (frame β X (ρ, a))) :=
  Proofs.eval_letPar M X e b γ ρ

theorem eval_letPar_flat (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar X e b) γ ρ =
      (fork M.pairing (fun i => TyDen (X i)) (fun i => M.eval (e i) γ ρ) >>=
        fun xs => M.eval b γ (slots β X (ρ, xs))) :=
  Proofs.eval_letPar_flat M X e b γ ρ

theorem eval_packed (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (Expr.let₁ (gather X e) (unpack β X b)) γ ρ = M.eval (letPar X e b) γ ρ :=
  Proofs.eval_packed M X e b γ ρ

theorem sat_unpack_iff (M : Model P) (X : Fin k → τ) (a b : Expr P Γ (scope β X).2 B) :
    Sat M ⟨Γ, _, _, B, unpack β X a, unpack β X b⟩ ↔ Sat M ⟨Γ, _, _, B, a, b⟩ :=
  Proofs.sat_unpack_iff M X a b

theorem evalShared_letPar (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.evalShared (letPar X e b) γ ρ =
      (fork M.pairing (fun i => TyDen (X i)) (fun i => M.evalShared (e i) γ ρ) >>=
        fun xs => M.evalShared b γ (slots β X (ρ, xs))) := by
  simp only [Model.evalShared_eq_eval, eval_letPar_flat]

theorem eval_letPar_reduct (σ : P ⟶ Q) (M : Model Q) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar X (fun i => (e i).map σ) (b.map σ)) γ ρ =
      (M.reduct σ).eval (letPar X e b) γ ρ := by
  rw [← map_letPar, Model.eval_reduct]

theorem eval_letPar_hom {M N : Model P} (f : M ⟶ N) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    f.app (M.eval (letPar X e b) γ ρ) = N.eval (letPar X e b) γ ρ :=
  Model.Hom.eval f _ γ ρ

end Silmaril.SSA.IndexedParallel
