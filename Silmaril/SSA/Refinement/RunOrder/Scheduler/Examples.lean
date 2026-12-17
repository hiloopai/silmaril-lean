module

import Silmaril.SSA.RunCong.ThreadLaws.Trees.Thms
import Silmaril.SSA.RunCong.Closed.Thms

/-! # Removing an immediate fork and join in the SC scheduler

Client for Neel Krishnaswami's *ssa-v2*, refinement §4.15 rows 7 and 9.
Use the [comparison of run premises](../../../../../docs/ssa/ssa-v2/comparisons/runs-5681a2c5.md)
to choose the observation and the required progress assumption.
-/

open SSA SSA.Nom SSA.Pool SSA.SepAlg
open scoped Pointwise ProdAlg

variable {N W F X Z : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  [Nominal N F] [Nominal N X] {S : ActSig}
  [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)}
  {D : Finset N} {h f w : W} {P Q : F}
  {κ : (thrSigF N F S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF N F S).R X}
  {c : Tree (thrSigF N F S).R Z} {r : Tree (thrSigF N F S).R X}

private noncomputable abbrev parallel (P Q : F)
    (κ : (thrSigF N F S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF N F S).R X)
    (c : Tree (thrSigF N F S).R Z) (r : Tree (thrSigF N F S).R X) : Tree (thrSigF N F S).R X :=
  SSA.Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κ c r)

private noncomputable abbrev serial (c : Tree (thrSigF N F S).R Z) (r : Tree (thrSigF N F S).R X) : Tree (thrSigF N F S).R X :=
  Tree.bind c fun _ => r

-- The principal of c can return. Nested children must stop instead of returning.
variable (w1 : NomSepAlg.W1 N W) (e : M.Equivariant) (i : M.NoInvent)
    (s : ∀ (π : FinPerm N) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Tree.ChildStops c)
    (left : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (parallel P Q κ c r) (h, emp))
    (right : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (serial c r) (h, emp))
    (start : Join h f w)

include w1 e i s hc left right start

-- Ordinary outcomes agree in every compatible frame, without I0.
example :
    M.withSched.out (run (St.init (parallel P Q κ c r).forget)) w =
      M.withSched.out (run (St.init (serial c r).forget)) w :=
  (EquivRet.out_closed_runs e i (EquivR.fork_join_runs w1 e s hc left right) start).1

-- Include possible blocking and rule out faults on both sides.
example (i0 : ∀ a v, M.step a v ≠ some ∅) :
    M.withSched.outPlus (run (St.init (parallel P Q κ c r).forget)) w =
      M.withSched.outPlus (run (St.init (serial c r).forget)) w ∧
    ¬ M.withSched.Faults (run (St.init (parallel P Q κ c r).forget)) w ∧
    ¬ M.withSched.Faults (run (St.init (serial c r).forget)) w := by
  obtain ⟨out, safe⟩ := EquivRet.outPlus_closed_runs e i i0 (EquivR.fork_join_runs w1 e s hc left right) start
  exact ⟨out, safe, right.not_faults_closed e start⟩
