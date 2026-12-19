module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Example
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Exit

/-! # Two live workers in the two typed SSA calculi

The program and its operational proof are independent extensions of Neel
Krishnaswami's single-worker handoff. -/

public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

variable {ps : List (Bool × Byte)} {m : Mem} {u : SailState V} {v : RAVState V}
    {tr : List (SailState V × RAVState V)}

/-- The actual two allocations and forks reach the common cut. -/
theorem enter : ∃ m,
    Coupled LegacyCode.source emptyHeap (SSA.RAGhostFree.target DesignatedCode.program) blank prelude
      LegacyCode.opened (fromSail m).2 DesignatedCode.running loaded ∧ Ready pair tasks (fromSail m) fromRAV :=
  Proofs.enter

/-- Only these workers are at base nodes in this window. -/
theorem closed : Closed pair tasks fromRAV :=
  Proofs.closed

/-- Both children are enabled while main must wait. -/
theorem overlap :
    DesignatedCode.running.Enabled (.inl 20) ∧ DesignatedCode.running.Enabled (.inl 21) ∧
      DesignatedCode.running.JoinWait 20 :=
  Proofs.overlap

/-- A child has no further stores after its last payload. -/
theorem ends (m : Mem) : Ends pair tasks (fromSail m) :=
  Proofs.ends m

/-- Characterize complete schedules by the two projected payload lists. -/
theorem full : Full ps ↔ Execution Consume tasks ps spent :=
  Proofs.full

/-- One reached cut works for every interleaving and every pair of given trajectories. -/
theorem bridge : ∃ m, start m ∧ ∀ ps, Full ps →
    (∃ us vs u v, Trace (CheckedStep pair) (fromSail m) ps us u ∧ Trace (RawStep pair) fromRAV ps vs v) ∧
    (∀ us vs u v, Trace (CheckedStep pair) (fromSail m) ps us u ∧ Trace (RawStep pair) fromRAV ps vs v ↔
      ∃ tr, Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v) ∧ tr.map Prod.fst = us ∧
        tr.map Prod.snd = vs ∧ Finish ps u v) :=
  Proofs.bridge

/-- Infer the worker sequence from each history-changing prefix after the forks. -/
theorem prefixes {bs : List (Finset Nat)} {vs : List (RAVState V)} :
    Trace Delta fromRAV bs vs v ↔ ∃ m ps ys tr u, start m ∧ Execution Consume tasks ps ys ∧
      labels ps = bs ∧ Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v) ∧ tr.map Prod.snd = vs :=
  Proofs.prefixes

/-- Recover all three stores on an unknown schedule and construct the common exit. -/
theorem three {bs : List (Finset Nat)} {vs : List (RAVState V)} (len : bs.length = 3) :
    Trace Delta fromRAV bs vs v ↔ ∃ m ps tr u, start m ∧ Full ps ∧ labels ps = bs ∧
      Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v) ∧ tr.map Prod.snd = vs ∧ Finish ps u v :=
  Proofs.three len

/-- Recover every successful store prefix using the two worker tickets. -/
theorem checked_prefix : ∃ m, start m ∧ ∀ ps us u,
    Trace (CheckedStep pair) (fromSail m) ps us u ↔
      ∃ ys v tr, Execution Consume tasks ps ys ∧ Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v) ∧
        tr.map Prod.fst = us ∧ Ready pair ys u v :=
  Proofs.checked_prefix

/-- Every full shuffle runs, returns 2 and retires both tickets. -/
theorem interleaved (h : Full ps) :
    ∃ q τ z, Coupled LegacyCode.source emptyHeap (SSA.RAGhostFree.target DesignatedCode.program) blank (word ps)
      q erasedHeap τ z ∧ q.site.pool.Done (value 2) ∧ τ.Done (value 2) ∧ z.mem = SSA.FMap.empty :=
  Proofs.interleaved h

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers
