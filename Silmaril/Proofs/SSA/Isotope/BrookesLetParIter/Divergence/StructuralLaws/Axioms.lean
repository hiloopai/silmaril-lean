module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Regression
public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Regression
open Silmaril.Semantics.Brookes.Divergence

run_cmd do
  for decl in [``Machine.parallel_swap_iso, ``Machine.parallel_assoc_iso,
      ``Machine.parallel_unit_left_iso, ``Machine.parallel_unit_right_iso,
      ``Machine.SilentReturn.bind, ``Machine.compare_return_extension,
      ``lower_swap, ``lower_assoc, ``lower_unitLeft, ``lower_unitRight, ``lower_letEta,
      ``assoc_racing_load, ``eta_matches_load_after_store_change] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
