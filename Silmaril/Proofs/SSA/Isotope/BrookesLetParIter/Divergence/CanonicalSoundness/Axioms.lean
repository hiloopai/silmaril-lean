module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness.Regression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness
open Silmaril.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness.Regression

run_cmd do
  for decl in [``lower_sound, ``observations, ``parallelEquivalent, ``eta_completes_with_writer,
      ``iterBind_productive_with_writer, ``native_eta_silent] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
