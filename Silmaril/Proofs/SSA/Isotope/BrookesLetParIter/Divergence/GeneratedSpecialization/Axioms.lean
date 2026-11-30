module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization

run_cmd do
  for decl in [``Remainder, ``rules, ``lower_sound, ``observations] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
