module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Completeness.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Composition.LetCase.Handled.Institution.Categorical.Ranked.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.RankedLoweringReplay

/-! # Completeness for the literal native lowerings of checked ranked entries -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open LambdaSSA.Acyclic.Positional.Capture (ReplayEqv)
open LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution
  (sig RankedValid traceRegionModel)
open LetCase.Structural.Finite (StructuralContext)
open LetSeq.StraightLine.Structural.Categorical (traceJ)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ]

/-- Equality of the original ordered trace arrows is equivalent to a native
derivation on the two exact finite-exit lowerings, at the original exit list. -/
theorem ranked_trace_iff_lowering_replay (e : RankedEquation (sig Φ))
    (input : StructuralContext e.1.bound) :
    (denoteRanked (traceJ (α := Empty) (Φ := Φ)) (traceRegionModel Φ) e.2.1 =
      denoteRanked (traceJ (α := Empty) (Φ := Φ)) (traceRegionModel Φ) e.2.2) ↔
      ReplayEqv false e.1.bound.toList e.2.1.toFiniteExit.toSSA e.2.2.toFiniteExit.toSSA e.1.exits :=
  ranked_trace_iff_lowering_replay_proof e input

/-- Validity in the existing supported categorical ranked models is equivalent
to the same native derivation between the literal lowered regions. -/
theorem rankedValid_iff_lowering_replay (e : RankedEquation (sig Φ))
    (input : StructuralContext e.1.bound) :
    RankedValid false e ↔
      ReplayEqv false e.1.bound.toList e.2.1.toFiniteExit.toSSA e.2.2.toFiniteExit.toSSA e.1.exits :=
  rankedValid_iff_lowering_replay_proof e input

end Silmaril.Isotope.Institution.Acyclic.Captured
