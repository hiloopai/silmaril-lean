module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Completeness.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Composition.LetCase.Handled.Institution.Categorical.Ranked.Thms

/-! # Categorical validity against native finite-exit derivations -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open CategoryTheory
open LambdaSSA.Acyclic.FiniteExit (replay_of_trace)
open LambdaSSA.Acyclic.Positional.Capture (ReplayEqv)
open LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution
  (sig RankedValid traceRegionModel traceRankedModel trace_supported)
open LetCase.Structural.Finite (StructuralContext)
open LetSeq.StraightLine.Structural.Categorical (traceJ)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ]

/-- Readback is valid in the supported categorical ranked models exactly when
the original finite-exit regions have a derivation at their ordered labels. -/
theorem finiteExit_replay_iff_rankedValid_proof (e : FiniteExitEquation (sig Φ)) (input : StructuralContext e.1.bound) :
    ReplayEqv false e.1.bound.toList e.2.1.toSSA e.2.2.toSSA e.1.exits ↔
      RankedValid false (readbackFiniteExit e) := by
  constructor
  · intro replay V C vcat ccat cart sym prem symPrem sumV sumC distV distC iter elgot J freyd central K supported
    apply (sat_readbackFiniteExit (ShrinkHoms.toShrinkHoms (Discrete.mk K)) e).2
    let := K.instructions
    let := K.coherent
    exact ReplayEqv.sound J K.types supported.shared replay e.2.1.toSSA_hasType e.2.2.toSSA_hasType
  · intro valid
    exact replay_of_trace input e.2.1 e.2.2
      ((sat_readbackFiniteExit (traceRankedModel Φ) e).1
        (valid (traceJ (α := Empty) (Φ := Φ)) (traceRegionModel Φ) trace_supported))

end Silmaril.Isotope.Institution.Acyclic.Captured
