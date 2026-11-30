module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Regression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Regression

run_cmd do
  for decl in [``compares, ``compares_imported,
      ``dispatcherRemainder, ``uniformity_with_square, ``canonical_native_eta,
      ``imported_iterBind, ``canonical_iterBind_silent] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
