module

import Silmaril.SSA.Refinement.RunOrder.Pool.Thms
import Silmaril.SSA.RunCong.Iter.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/-! # Comparing SC loop iterations on runs

Public clients for Neel Krishnaswami's *ssa-v2*, refinement §4.15 row 2.
See the [iteration guide](../../../../../docs/ssa/ssa-v2/comparisons/iteration-on-runs.md).
-/

open SSA SSA.Nom SSA.Pool SSA.Refinement
open scoped Pointwise ProdAlg

variable {N W F A Y : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  [Nominal N F] [Nominal N A] [Nominal N Y] {S : ActSig}
  [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)}
  {c d : A → Tree (thrSigF N F S).R (Y ⊕ A)}
  {J : Finset N → Set (A × Part N W F)} {sd D : Finset N} {a : A} {p : Part N W F}

-- For each pair of counts, a comparison on the fault-free domain suffices.
-- Only the upper body's validity is needed for this change of order.
example (w : NomSepAlg.W1 N W) (m : ∀ k, M.PersAct k) (e : M.Equivariant) (i : M.NoInvent)
    (s : ∀ (π : FinPerm N) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (j : ∀ D D', D ⊆ D' → J D ⊆ J D') (r : FunSupports (↑sd : Set N) d)
    (v : Iter.BodyValid M sem J sd d) (n k : ℕ) (hs : sd ⊆ D)
    (ha : Supports (↑D : Set N) (Tree.ret a : Tree (thrSigF N F S).R A)) (hp : (a, p) ∈ J D) :
    LeRet M sem D (Tree.rounds c n a) (Tree.rounds d k a) p ↔
      NoFault.LeS M sem (fun _ => ∅) D (Tree.rounds c n a) (Tree.rounds d k a) p :=
  RunOrder.leR_fixed_iff (Iter.BodyValid.rounds w m e i s j r v k D a p hs ha hp)

-- With both bodies valid and a cofinal family of comparisons, transfer
-- divergence at the observer state and infinitely many marked moves.
example (h : Iter.RoundsHyp M sem J sd c d) (hs : sd ⊆ D)
    (ha : Supports (↑D : Set N) (Tree.ret a : Tree (thrSigF N F S).R A)) (hp : (a, p) ∈ J D) :
    ShowsInfS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger d a) p :=
  (LeRet.dagger_of_rounds_runs h hs ha hp).shows.inf
