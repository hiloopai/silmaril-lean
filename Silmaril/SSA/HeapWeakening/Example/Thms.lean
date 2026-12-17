module

public import Silmaril.SSA.HeapWeakening.Example.Defs
import Silmaril.Proofs.SSA.HeapWeakening.Example.Typing
import Silmaril.Proofs.SSA.HeapWeakening.Example.Boundary

/-! # Recursive choice beyond the finite producer test

New results for **Neel Krishnaswami**'s *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.HeapWeakening.Example
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence ObservationRelay

variable (N : Type) [DecidableEq N] [Infinite N] {Δ : Ctx sig}

/-- One total nonblocking typing, using no replacement. -/
theorem typing : On (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N) NoReplace (code N).typing :=
  Proofs.typed

/-- Every parameter admits an isolated fresh output cell. -/
theorem isolated (γ : (model N).env [Addr]) : IsolatedCell.Hidden (code N).Q γ :=
  Proofs.isolated N γ

/-- No equation at all is derivable on the ordinary post, at any stoup. -/
theorem no_raw {K : LTyR (model N) [Addr, Addr] Blocks} {s : RTm (model N) [Addr, Addr] Blocks .reg} :
    ¬ WithHeap (.eqReg K (guard N) s (cell N)) :=
  Proofs.no_raw N

/-- Stopping at allocation leaves an observation of an unconfined footprint. -/
theorem stopped : ¬ Ready (code N) (relay false (code N).c) :=
  Proofs.stopped N

/-- The two-block fix is outside the finite grammar, at every pair of bounds. -/
theorem not_path (d n : ℕ) : ¬ HeapTypicality.Observed.Path .unit d n (code N).c :=
  Proofs.not_path N d n

/-- Both the recursive label and the allocation continuation are visited. -/
theorem ready : Ready (code N) (relay true (code N).c) :=
  .inl (relayed_of_noInhale (by trivial))

/-- All pure substitutions, including adding an arbitrary number of locations. -/
theorem comparison (σ : Subst [Addr] Δ) :
    WithHeap (subst (heapSubst N) (ProducerTest.equation (code N)) σ) :=
  HeapWeakening.equation σ (ready N) ((HeapWeakening.Checked.of_noReplace (typing N)).substitute σ)

end SSA.HeapWeakening.Example
