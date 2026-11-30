module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Bind.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.ComparisonRegression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Bind

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression (Γ β)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Semantics.Brookes.Divergence

private def seed : HasType Instr Γ β .unit Silmaril.unit := .unit

private def body : HasType Instr Γ (.snoc β Silmaril.unit)
    (.inr .unit) (coprod Silmaril.empty Silmaril.unit) := .inr .unit

private def boundLoop :=
  lowerNative (.let₁ seed (.iter HasType.newest body.underBinder)) PUnit.unit PUnit.unit

/-- The explicit seed binder preserves the concrete empty-word infinite run. -/
private theorem iterBind_preserves_silent (s : Store) :
    boundLoop.machine.SilentDivergence boundLoop.entry s [] := by
  have silent : Native.Regression.silentLoop.machine.SilentDivergence
      Native.Regression.silentLoop.entry s [] :=
    (Native.mutual_observations (Native.equivalent_letEta Native.Regression.loop
      PUnit.unit PUnit.unit)).1.2.2 s [] (Native.Regression.eta_preserves_silent s)
  exact ((iterBind_parallelEquivalent seed body PUnit.unit PUnit.unit).1 .hole).2.2 s [] silent

run_cmd do
  for decl in [``iterBind, ``iterBind_parallelEquivalent, ``iterBind_preserves_silent] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Bind
