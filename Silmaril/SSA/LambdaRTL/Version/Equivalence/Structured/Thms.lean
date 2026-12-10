module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Defs
import Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.Scope
import Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.Normalize
import Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.Rename

/-! The structured compiler agrees literally with acyclic versioning on the
embedding. Its invariant encodes transfers to enclosing labels and self-jumps. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.Elgot

universe v w
variable {V W L : Type w} {F : Type v} {M : Type w → Type w} {α : Type w}
variable [DecidableEq V] [DecidableEq L]

theorem versionTop_ofAcyclic (r : Region V L F) :
    versionTop (.ofAcyclic r) = .ofAcyclic (Version.versionTop r) :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.version_embed r _ _ _ _

theorem versionTop_mapOp {G : Type v} (h : F → G) (r : Loop.Region V L F) :
    versionTop (r.mapOp h) = (versionTop r).mapOp h :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.version_map h r _ _ _ _

theorem version_isSSA (r : Loop.Region V L F) (env : L → Option (List V)) (live : List V)
    (cur : V → ℕ) (d : ℕ) (Γ : Finset (V × ℕ))
    (hl : ∀ ℓ ys, env ℓ = some ys → ∀ y ∈ ys, y ∈ live) (hd : ∀ p ∈ Γ, p.2 ≤ d)
    (hc : ∀ z, z ∈ (skeleton r).fvList ∨ z ∈ live → (z, cur z) ∈ Γ) :
    (version env live cur d r).IsSSA Γ :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.version_isSSA r env live cur d Γ hl hd hc

theorem versionTop_isSSA (r : Loop.Region V L F) :
    (versionTop r).IsSSA (initCtx (skeleton r)) :=
  version_isSSA r _ [] _ 0 _ (fun _ _ h => by cases h) (by simp [initCtx]) (by simp [initCtx])

variable [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]

/-- In-scope exits carry the argument and live-ins from the jumping store. -/
theorem version_evalSSA (m : Model F M α) (pairs : m.PairLawful) (r : Loop.Region V L F)
    (env : L → Option (List V)) (live : List V) (cur : V → ℕ) (d : ℕ)
    (σ : V → α) (ρ : V × ℕ → α)
    (hl : ∀ ℓ ys, env ℓ = some ys → ∀ y ∈ ys, y ∈ live)
    (hc : ∀ z, z ∈ (skeleton r).fvList ∨ z ∈ live → ρ (z, cur z) = σ z) :
    (version env live cur d r).evalSSA m ρ = r.evalRTL m σ >>= fun e => pure (enc m env e) :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.version_evalSSA m pairs r env live cur d σ ρ hl hc

/-- No termination or no-clobber hypothesis on the source. -/
theorem versionTop_evalSSA (m : Model F M α) (pairs : m.PairLawful) (r : Loop.Region V L F)
    (σ : V → α) (ρ : V × ℕ → α) (h : ∀ y, ρ (y, 0) = σ y) :
    (versionTop r).evalSSA m ρ = r.evalObs m σ := by
  rw [versionTop, version_evalSSA m pairs r _ [] _ 0 σ ρ (fun _ _ e => by cases e)
    (fun y _ => h y), Loop.Region.evalObs, ← bind_pure_comp]
  rfl

/-- Reading renamed SSA as RTL needs injectivity only on the support and context. -/
theorem rename_evalObs [DecidableEq W] (m : Model F M α) (f : V → W) {S : Finset V}
    (inj : Set.InjOn f S) (r : Loop.Region V L F) (sub : (skeleton r).vars ⊆ S)
    (Γ : Finset V) (hΓ : Γ ⊆ S) (s : r.IsSSA Γ) (ρ : W → α) :
    (rename f r).evalObs m ρ = r.evalSSA m (ρ ∘ f) :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.rename_evalObs f inj m r sub Γ hΓ s ρ

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured
