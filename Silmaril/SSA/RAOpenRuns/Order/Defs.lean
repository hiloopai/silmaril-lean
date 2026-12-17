module

public import Silmaril.SSA.RAOpenRuns.Simulation.Thms

/-!
# Five observations of open non-atomic RA runs

Neel Krishnaswami proposed an order on RA pools in
`notes/concurrent/total-runs.md`, P5. This independent version
executes with views and observes erased resources.
-/

@[expose] public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- No observer can inspect a timestamp or the contents of a private view.
The final annotated pool, including table, outbox and rest, remains observable. -/
inductive Observation (S : ActSig.{0}) (E : Pool.Env A W F X)
  | ends (σ : Cfg A S W F X) (q : E.Q)
  | covers (q : E.Q)
  | divAt (q : E.Q)
  | infs
  | stuck (q : E.Q)

/-- Interpret an observation by Krishnaswami's SC relations. -/
def showsSC (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (x : Base S E) : Observation S E → Prop
  | .ends σ q => Ends M sem E x.1 x.2.1 x.2.2 σ q
  | .covers q => Covers M sem E x.1 x.2.1 x.2.2 q
  | .divAt q => DivAt M sem E x.1 x.2.1 x.2.2 q
  | .infs => Infs M sem E x.1 x.2.1 x.2.2
  | .stuck q => StuckAt M sem E x.1 x.2.1 x.2.2 q

variable (R : Over M Mem) (sem : F → Set (Part A W F))

/-- The witnesses are actual RA runs. In particular `divAt` continues
at the reached history and `infs` uses one coinductive marked run. -/
def shows (E : Pool.Env A W F X) (C : Plan S E) (u : State S E Mem) : Observation S E → Prop
  | .ends σ q => σ.pool.dom = ∅ ∧ ∃ D h, (system R sem E C).Reach u ((D, σ, q), h)
  | .covers q => ∃ D σ h, (system R sem E C).Reach u ((D, σ, q), h)
  | .divAt q => ∃ D σ h, (system R sem E C).Reach u ((D, σ, q), h) ∧
      (system R sem E C).Div ((D, σ, q), h)
  | .infs => (system R sem E C).Inf u
  | .stuck q => ∃ D σ h, (system R sem E C).Reach u ((D, σ, q), h) ∧ σ.pool.dom ≠ ∅ ∧
      (system R sem E C).Dead ((D, σ, q), h)

/-- Every observation of the first RA pool is possible at the second. -/
def PoolLe (E : Pool.Env A W F X) (C : Plan S E) (u v : State S E Mem) : Prop :=
  ∀ o, shows R sem E C u o → shows R sem E C v o

/-- RA-R2 on the validity domain of RA-R1. Compare in every named,
fitting observer, for every compatible plan and every pair of current
histories. Singleton starts can have a run token and a nonempty table. -/
structure LeR (Sp : Finset A → Set (Part A W F)) (s : Finset A)
    (c c' : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop where
  valid : ValidRuns M sem (fun _ => Set.univ) Sp s c p
  valid' : ValidRuns M sem (fun _ => Set.univ) Sp s c' p
  compare : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (C : Plan S E),
    Compatible M E C → ∀ D q t T o, s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) → ∀ h h',
      Current R D (Cfg.one T t c p o) (E.part q) h →
      Current R D (Cfg.one T t c' p o) (E.part q) h' →
      PoolLe R sem E C ((D, Cfg.one T t c p o, q), h) ((D, Cfg.one T t c' p o, q), h')

/-- A main thread returns without stopping. -/
abbrev LeRet (s : Finset A) (c c' : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  LeR R sem (fun _ => ∅) s c c' p

end SSA.RAOpenRuns
