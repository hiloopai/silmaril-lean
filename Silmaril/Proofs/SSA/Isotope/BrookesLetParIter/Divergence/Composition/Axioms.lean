module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Equation
public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Transitive axiom audit for multi-step SC iteration -/

open Lean Elab Command
open Silmaril.Semantics.Brookes.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Composition.Regression

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition

public meta def auditAxioms : CommandElabM Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    ``Machine.completed_returning,
    ``Machine.completed_indexed,
    ``Machine.completed_bind,
    ``Machine.completed_feedback,
    ``Machine.completed_iterateMachines,
    ``Machine.bind_steps_left_iff,
    ``Machine.bind_steps_right,
    ``Machine.feedback_steps_body,
    ``Machine.InfiniteRun.prefix_mapControl,
    ``completed_evalIterMachines,
    ``completed_denote_iterMachines,
    ``loop_agrees,
    ``loop_returns,
    ``loop_productive,
    ``dispatch_silent,
    ``loop_letEta_generated,
    ``etaLoop_agrees,
    ``loop_letEta_observations]
  let env ← getEnv
  for decl in declarations do
    unless env.contains decl do throwError "Missing audit declaration {decl}"
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"

run_cmd auditAxioms

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition
