module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Replay

/-!
# Changing just the observer or just the pool

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

variable {G D : Finset A} {u : State S E} {π : FinPerm A}

/-- Neither side has forgotten the renaming at the start. -/
theorem BeforeForget.shared (h : BeforeForget M sem E π u) : Shared π u := by
  cases h <;> assumption

variable (en : E.Named G) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include en he hs

/-- Every disagreement can be retired independently when either
side ceases to distinguish it. The other side may still remember. -/
theorem infs_peer {σ : Cfg A S W F X} {q : E.Q} (ps : List (FinPerm A))
    (comm : ∀ π ∈ ps, ∀ ρ ∈ ps, Commute π ρ) (fixed : ∀ π ∈ ps, ∀ i ∈ G, π i = i)
    (reserved : ∀ π ∈ ps, ∀ i ∉ D, π i = i)
    (part : ∀ π ∈ ps, π • E.part q = E.part q)
    (free : ∀ π ∈ ps, ¬ BeforeForget M sem E π (D, σ, q))
    (yes : Infs M sem E D σ q) : Infs M sem E D σ (ps.prod • q) :=
  Proofs.infs_peer en he hs ps comm fixed reserved part free yes

/-- Keep the original observer, including its private state. -/
theorem infs_pool {σ : Cfg A S W F X} {q : E.Q} (π : FinPerm A)
    (fixed : ∀ i ∈ G, π i = i) (reserved : ∀ i ∉ D, π i = i)
    (part : π • E.part q = E.part q) (free : ¬ BeforeForget M sem E π (D, σ, q))
    (yes : Infs M sem E D σ q) : Infs M sem E D (π⁻¹ • σ) q :=
  Proofs.infs_pool en he hs π fixed reserved part free yes

end SSA.Pool.UniformSwap.Contact
