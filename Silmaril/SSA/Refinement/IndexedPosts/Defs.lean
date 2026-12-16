module

public import Silmaril.SSA.JoinInvariant.Thms
public import Silmaril.SSA.Refinement.Observations.Examples.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms

/-! The return clause of Neel Krishnaswami's proposed run validity in
*ssa-v2*, concurrent/invariant-safety.md §1.1 at a2ebf544.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.Refinement.IndexedPosts

open Nom SepAlg Pool
open scoped ProdAlg
universe u

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Clause (R-r) alone. In every state reachable from an admissible
start, only the designated thread may have a result in the outbox.
Test its postcondition at the names known in that state. -/
def Returns (M : Machine A S W) (sem : F → Set (Part A W F))
    (Q : Finset A → Set (X × Part A W F)) (Sp : Finset A → Set (Part A W F))
    (D : Finset A) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D₀ q t T o,
    D ⊆ D₀ → Start E D₀ T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ D₁ σ q',
    (sys M sem E).Reach (D₀, Cfg.one T t c p o, q) (D₁, σ, q') →
    ∀ s x p', σ.out.val s = some (x, p') → s = t ∧ (x, p') ∈ Q D₁

/-- A monotone, permutation-invariant postcondition that ignores both
the returned value and the part. -/
def atLeast {A Y : Type u} (n : ℕ) (D : Finset A) : Set Y := {_y | n ≤ D.card}

end SSA.Refinement.IndexedPosts
