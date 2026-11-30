module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Completeness.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Composition.LetCase.Handled.Institution.Categorical.Ranked.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FiniteExit.CompletenessInstitution

/-! # Finite-exit replay and validity under ranked readback -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open LambdaSSA.Acyclic.Positional.Capture (ReplayEqv)
open LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution (sig RankedValid)
open LetCase.Structural.Finite (StructuralContext)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ]

/-- Readback is valid in the supported categorical ranked models exactly when
the original finite-exit regions have a derivation at their ordered labels. -/
theorem finiteExit_replay_iff_rankedValid (e : FiniteExitEquation (sig Φ)) (input : StructuralContext e.1.bound) :
    ReplayEqv false e.1.bound.toList e.2.1.toSSA e.2.2.toSSA e.1.exits ↔
      RankedValid false (readbackFiniteExit e) :=
  finiteExit_replay_iff_rankedValid_proof e input

end Silmaril.Isotope.Institution.Acyclic.Captured
