module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Regression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression

run_cmd do
  for decl in [``lowerNative, ``lowerNative_nativeTyping, ``completed_lowerNative,
      ``imported_eta, ``exact_endpoint, ``cast_load_visible, ``nested_coercions] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
