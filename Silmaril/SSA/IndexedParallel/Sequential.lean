module

public import Silmaril.SSA.IndexedParallel.Datatypes
import Silmaril.Proofs.SSA.IndexedParallel.Datatypes
import Silmaril.Proofs.SSA.IndexedParallel.Sequential

/-! # Native congruence, relabelling and evaluation of ordered tuples and sums -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

theorem map_letTuple (σ : P ⟶ Q) (X : Fin k → τ) (e : Expr P Γ β (result X))
    (b : Expr P Γ (scope β X).2 B) :
    (letTuple X e b).map σ = letTuple X (e.map σ) (b.map σ) :=
  Proofs.map_letTuple σ X e b

theorem map_tag (σ : P ⟶ Q) (X : Fin k → τ) (i : Fin k) (a : Expr P Γ β (X i)) :
    (tag X i a).map σ = tag X i (a.map σ) :=
  Proofs.map_tag σ X i a

theorem map_dispatch (σ : P ⟶ Q) (X : Fin k → τ) (e : Expr P Γ β (choice X)) (b : Arms P Γ β X B) :
    (dispatch X e b).map σ = dispatch X (e.map σ) (fun i => (b i).map σ) :=
  Proofs.map_dispatch σ X e b

variable [Subtyping τ]

theorem serial_congr (z : ε) (X : Fin k → τ) (e f : Branches P Γ β X)
    (h : ∀ i, Related z (e i) (f i)) : Related z (serial X e) (serial X f) :=
  Proofs.serial_congr z X e f h

theorem letTuple_congr (z : ε) (X : Fin k → τ) (e f : Expr P Γ β (result X))
    (b c : Expr P Γ (scope β X).2 B) (h : Related z e f) (g : Related z b c) :
    Related z (letTuple X e b) (letTuple X f c) :=
  Proofs.letTuple_congr z X e f b c h g

theorem tag_congr (z : ε) (X : Fin k → τ) (i : Fin k) (a b : Expr P Γ β (X i))
    (h : Related z a b) : Related z (tag X i a) (tag X i b) :=
  Proofs.tag_congr z X i a b h

theorem dispatch_congr (z : ε) (X : Fin k → τ) (e f : Expr P Γ β (choice X)) (b c : Arms P Γ β X B)
    (h : Related z e f) (g : ∀ i, Related z (b i) (c i)) : Related z (dispatch X e b) (dispatch X f c) :=
  Proofs.dispatch_congr z X e f b c h g

open LetIter.ProofRelevant.Semantics
variable [TypeModel.{u, v} τ] [Bot ε]

theorem eval_serial_bind (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (γ : CtxDen Γ) (ρ : BoundDen β) {R : Type v} (t : TyDen (result X) → M.Carrier R) :
    (M.eval (serial X e) γ ρ >>= t) =
      (IndexedProducts.sequence (fun i => M.eval (e i) γ ρ) >>= fun xs => t ((fields X).symm xs)) :=
  Proofs.eval_serial_bind M X e γ ρ t

theorem eval_serial (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (serial X e) γ ρ =
      (fields X).symm <$> IndexedProducts.sequence (fun i => M.eval (e i) γ ρ) :=
  Proofs.eval_serial M X e γ ρ

theorem eval_letTuple (M : Model P) (X : Fin k → τ) (e : Expr P Γ β (result X))
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letTuple X e b) γ ρ = (M.eval e γ ρ >>= fun a => M.eval b γ (frame β X (ρ, a))) :=
  Proofs.eval_letTuple M X e b γ ρ

theorem eval_letTuple_serial (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (scope β X).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letTuple X (serial X e) b) γ ρ =
      (IndexedProducts.sequence (fun i => M.eval (e i) γ ρ) >>= fun xs => M.eval b γ (slots β X (ρ, xs))) :=
  Proofs.eval_letTuple_serial M X e b γ ρ

theorem eval_tag (M : Model P) (X : Fin k → τ) (i : Fin k) (a : Expr P Γ β (X i))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (tag X i a) γ ρ = (M.eval a γ ρ >>= fun v => pure ((variants X).symm ⟨i, v⟩)) :=
  Proofs.eval_tag M X i a γ ρ

theorem eval_dispatch (M : Model P) (X : Fin k → τ) (e : Expr P Γ β (choice X)) (b : Arms P Γ β X B)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (dispatch X e b) γ ρ = (M.eval e γ ρ >>= fun x =>
      let y := variants X x
      M.eval (b y.1) γ (ρ, y.2)) :=
  Proofs.eval_dispatch M X e b γ ρ

theorem eval_dispatch_tag (M : Model P) (X : Fin k → τ) (i : Fin k) (a : Expr P Γ β (X i))
    (b : Arms P Γ β X B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (dispatch X (tag X i a) b) γ ρ = M.eval (a.let₁ (b i)) γ ρ :=
  Proofs.eval_dispatch_tag M X i a b γ ρ

end Silmaril.SSA.IndexedParallel
