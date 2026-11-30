module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Thms
import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

run_cmd do
  for decl in [``Machine.compare_returning_bind, ``Machine.compare_return_controls,
      ``Machine.map_return_iso, ``Machine.parallel_map_return_iso,
      ``lower_purePair_of, ``lower_map_of, ``lower_parCaseLeft_of, ``lower_parCaseRight_of,
      ``lower_purePair, ``lower_map, ``lower_parCaseLeft, ``lower_parCaseRight] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
