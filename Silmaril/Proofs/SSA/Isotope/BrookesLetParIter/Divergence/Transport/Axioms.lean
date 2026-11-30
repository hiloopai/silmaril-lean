module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Regression
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.LetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Transport.Regression

run_cmd do
  for decl in [``pullBound, ``get_pullBound, ``pullBound_up, ``pullBound_succ,
      ``pullBound_underBinder, ``pullBound_underTwoBinders,
      ``lower_rename, ``lower_lift, ``lower_underBinder, ``lower_underTwoBinders,
      ``contraction, ``lifted_parallel_loop, ``under_one, ``under_two] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
