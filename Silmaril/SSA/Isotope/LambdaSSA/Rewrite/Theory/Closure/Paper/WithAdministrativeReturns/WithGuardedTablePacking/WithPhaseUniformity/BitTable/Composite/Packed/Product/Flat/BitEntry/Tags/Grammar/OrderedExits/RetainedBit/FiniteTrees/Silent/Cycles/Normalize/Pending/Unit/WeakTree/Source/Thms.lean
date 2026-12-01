module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Evaluation

/-! # Original retained-Bit CFGs in the weak-tree runner

The exact compiler square connects two literal weak runs. It leaves the
ordered outward encoding and the two public selector values intact.
The finite observations and the directional worklist therefore apply
to the original regions, including a reported left-only trace.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source

open Silmaril.Elgot.ITree (HasTrace TraceLE eq_iff_traceLE)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open TwoExitPoll (Result)

variable {K L m : Nat}

/-- Finite retained-Bit observations encode the weak trees in the value universe. -/
theorem small_tree (A : Type) : Small.{0} (Silmaril.Elgot.ITree.Tree Events A) :=
  small_weak_proof A

/-- The exact Unit region produced by the executable compiler has the same
weak tree as the written source at the chosen header. -/
theorem runAt_eq_compiled (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    runAt t i q = runRegion (Outline.compile t i).table (Outline.compile t i).select q :=
  compile_runLiteral_proof t i q

theorem runAt_hasTrace (t : Table K m) (i : Fin (K+1)) (q : Bool)
    (w : Word) (r : Except RequestTag Result) :
    HasTrace (runAt t i q) (trace w r) ↔ (r,w) ∈ (observe (t.enter i) q).outcomes := by
  let c := Outline.compile t i
  have same := observe_eq_of_valid (WithPhaseUniformity.valid_of_eqv false
    (Outline.compile_replay t i) (t.enter_typed i).hasType (c.table.enter_typed c.select).hasType) q
  rw [runAt_eq_compiled, runRegion_hasTrace, same]
  rfl

/-- The source worklist tests the weak trace order at both written entries. -/
theorem sourceIncluded_iff_traceLE (t : Table K m) (u : Table L m) :
    Check.Refinement.sourceIncluded t u = true ↔
      ∀ q, TraceLE (runAt t t.start q) (runAt u u.start q) :=
  (included_iff_traceLE (Outline.compile t t.start).table (Outline.compile u u.start).table
    (Outline.compile t t.start).select (Outline.compile u u.start).select).trans
      (forall_congr' fun q => by rw [runAt_eq_compiled, runAt_eq_compiled])

/-- The checker preserves the input, completed exchanges, and final pending
tag or positional return of the exact witness. -/
theorem sourceCounterexample_trace {t : Table K m} {u : Table L m} {w : Check.Witness m}
    (found : Check.Refinement.sourceCounterexample t u = some w) :
    HasTrace (runAt t t.start w.input) (trace w.word w.observation.outcome) ∧
      ¬ HasTrace (runAt u u.start w.input) (trace w.word w.observation.outcome) := by
  obtain ⟨left, separates⟩ := Check.Refinement.sourceCounterexample_sound found
  rw [runAt_hasTrace, runAt_hasTrace]
  simp only [Check.Witness.DistinguishesRegions, left, ↓reduceIte] at separates
  exact separates

theorem runAt_eq_iff_mutual_traceLE (t : Table K m) (u : Table L m)
    (i : Fin (K+1)) (j : Fin (L+1)) (q : Bool) :
    runAt t i q = runAt u j q ↔ TraceLE (runAt t i q) (runAt u j q) ∧ TraceLE (runAt u j q) (runAt t i q) :=
  eq_iff_traceLE

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source
