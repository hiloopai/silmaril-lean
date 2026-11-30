module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Completeness.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Composition.LetCase.Handled.Institution.Categorical.Ranked.Thms

/-! # Transport finite-exit replay along the exact ranked lowering -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open LambdaSSA.Acyclic.FiniteExit (replay_iff_trace)
open LambdaSSA.Acyclic.Positional.Capture (ReplayEqv)
open LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution
  (sig RankedValid traceRankedModel traceRegionModel sat_iff_denoteRanked
    rankedValid_iff_trace emitted_case separated_of_structural)
open LetCase.Structural.Finite (StructuralContext)
open LetSeq.StraightLine.Structural.Categorical (traceJ)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ]

private theorem ranked_lowering_replay_iff_traceSat (e : RankedEquation (sig Φ))
    (input : StructuralContext e.1.bound) :
    ReplayEqv false e.1.bound.toList e.2.1.toFiniteExit.toSSA e.2.2.toFiniteExit.toSSA e.1.exits ↔
      (rankedRoom (traceJ (α := Empty) (Φ := Φ)) (sig Φ)).Sat (traceRankedModel Φ) e :=
  (replay_iff_trace input e.2.1.toFiniteExit e.2.2.toFiniteExit).trans
    (sat_rankedFiniteExit (traceRankedModel Φ) e)

theorem ranked_trace_iff_lowering_replay_proof (e : RankedEquation (sig Φ))
    (input : StructuralContext e.1.bound) :
    (denoteRanked (traceJ (α := Empty) (Φ := Φ)) (traceRegionModel Φ) e.2.1 =
      denoteRanked (traceJ (α := Empty) (Φ := Φ)) (traceRegionModel Φ) e.2.2) ↔
      ReplayEqv false e.1.bound.toList e.2.1.toFiniteExit.toSSA e.2.2.toFiniteExit.toSSA e.1.exits :=
  ((ranked_lowering_replay_iff_traceSat e input).trans (sat_iff_denoteRanked (traceRegionModel Φ) e)).symm

theorem rankedValid_iff_lowering_replay_proof (e : RankedEquation (sig Φ))
    (input : StructuralContext e.1.bound) :
    RankedValid false e ↔
      ReplayEqv false e.1.bound.toList e.2.1.toFiniteExit.toSSA e.2.2.toFiniteExit.toSSA e.1.exits :=
  (rankedValid_iff_trace e (by rw [emitted_case]; exact separated_of_structural input)).trans
    (ranked_lowering_replay_iff_traceSat e input).symm

end Silmaril.Isotope.Institution.Acyclic.Captured
