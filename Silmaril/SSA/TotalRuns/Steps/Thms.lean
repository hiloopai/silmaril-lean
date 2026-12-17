module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Rank.Thms
public import Silmaril.SSA.TotalRuns.Steps.Defs

import Silmaril.Proofs.SSA.TotalRuns.Steps

/-! Neel Krishnaswami, *ssa-v2*, `notes/concurrent/total-runs.md` §6
(`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`). Independent Silmaril proofs.
See `docs/ssa/ssa-v2/comparisons/total-runs.md`. -/

public section

namespace SSA.TotalRuns

universe u

variable {Y : Type*} {L : Sys Y} {f : ℕ → Y}

/-- On any infinite path, all transitions past some index must be observer
moves. The index may depend on the path. -/
theorem eventually_moves (hf : FiniteSteps L (f 0)) (h : ∀ i, L.tr (f i) (f (i + 1))) :
    ∃ n, ∀ i ≥ n, ¬ L.step (f i) (f (i + 1)) :=
  Proofs.eventually_moves hf h

open Nom SepAlg Pool
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {lvl : F → ℕ} {E : Pool.Env A W F X}

variable {s : Finset A × Cfg A S W F X × E.Q} {k : A → Ordinal.{u}}

/-- Pools with total ranks for all live threads satisfy T-fin beside any observer. -/
theorem ranked (g : GoodTot M sem lvl s.1 s.2.1 k) :
    FiniteSteps (Pool.sys M sem E) s :=
  Proofs.ranked g

/-- P2 for one initial thread. No condition on the observer or machine actions
is needed. Both posts, the lockset and the initial token may be arbitrary. -/
theorem finiteSteps {Q : PostT A W F X} {Sp : PostP A W F} {D D' : Finset A}
    {c : Tree (thrSigF A F S).R X} {p : Part A W F} {m : WithTop ℕ} {O : Finset ℕ}
    (safe : M.SafeDTotRev True sem lvl Q Sp D c p m O) (sub : D ⊆ D')
    (T : Tbl A W F) (t : A) (o : Option F) (q : E.Q) :
    FiniteSteps (Pool.sys M sem E) (D', Cfg.one T t c p o, q) :=
  Proofs.finiteSteps safe sub T t o q

end SSA.TotalRuns
