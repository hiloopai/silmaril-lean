module

public import Silmaril.SSA.Isotope.LetParIter.Substitution.Defs
public import Silmaril.SSA.Isotope.LetParIter.Interpretation.Defs
import Silmaril.Proofs.SSA.Isotope.LetParIter.Substitution

/-! # Bound environment transport for typed LetParIter renaming -/

public section

namespace Silmaril.Isotope.LetParIter

open LetIter.ProofRelevant.Semantics

universe u v w q r

variable {τ : Type u} [TypeFormers τ] [Subtyping τ] [TypeModel.{u, v} τ]
  {n k : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ k}

@[simp] theorem get_envOf (β : BoundCtx τ n)
    (f : (i : Fin n) → TyDen (β.get i)) (i : Fin n) : BoundDen.get (envOf β f) i = f i :=
  Proofs.get_envOf β f i

@[simp] theorem get_pullBound (r : BoundCtx.Renaming β δ) (ρ : BoundDen δ) (i : Fin n) :
    BoundDen.get (pullBound r ρ) i = r.typed i ▸ BoundDen.get ρ (r.toFun i) :=
  Proofs.get_envOf β _ i

@[simp] theorem pullBound_up (r : BoundCtx.Renaming β δ) (ρ : BoundDen δ)
    (A : τ) (a : TyDen A) : pullBound (r.up A) (ρ, a) = (pullBound r ρ, a) :=
  Proofs.pull_up r ρ A a

@[simp] theorem pullBound_succ (ρ : BoundDen β) (A : τ) (a : TyDen A) :
    pullBound (BoundCtx.Renaming.succ β A) (ρ, a) = ρ :=
  Proofs.pull_succ ρ A a

@[simp] theorem pullBound_underBinder (ρ : BoundDen β) {X Y : τ} (x : TyDen X) (y : TyDen Y) :
    pullBound (BoundCtx.Renaming.underBinder β X Y) ((ρ, x), y) = (ρ, y) :=
  Proofs.pull_underBinder ρ x y

@[simp] theorem pullBound_underTwoBinders (ρ : BoundDen β) {X Y Z : τ}
    (x : TyDen X) (y : TyDen Y) (z : TyDen Z) :
    pullBound (BoundCtx.Renaming.underTwoBinders β X Y Z) (((ρ, x), y), z) = ((ρ, y), z) :=
  Proofs.pull_underTwoBinders ρ x y z

/-- Substituting images that denote prescribed values gives the denotation
at the environment of those values. -/
theorem denote_bsubst {ν : Type w} [DecidableEq ν] {Φ : Type q} [HasTy Φ τ]
    {ε : Type r} [HasEff Φ ε] [Bot ε]
    {m : Type v → Type v} [Monad m] [Elgot.Iterate m] [InstructionModel Φ τ ε m]
    (P : Elgot.ParallelPairing m) {Γ : Ctx ν τ} {t : Tm ν Φ n} {A : τ}
    {σ : Fin n → Tm ν Φ k}
    (d : Parallel.Derivation Φ Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (hs : ∀ i, denote (ε := ε) P (s i) γ ρ = pure (BoundDen.get ξ i)) :
    denote (ε := ε) P (Typing.bsubst s d) γ ρ = denote (ε := ε) P d γ ξ :=
  Proofs.denote_bsubst P γ d s ρ ξ hs

end Silmaril.Isotope.LetParIter
