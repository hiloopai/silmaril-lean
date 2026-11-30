module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Unfold.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native

run_cmd do
  for decl in [``iterUnfold_compares, ``iterUnfold_parallelEquivalent] do
    let axioms ← collectAxioms decl
    for name in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throwError "{decl} transitively uses {name}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
