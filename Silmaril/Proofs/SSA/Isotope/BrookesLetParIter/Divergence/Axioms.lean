module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Regression
public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Transitive axiom audit for divergence-sensitive SC iteration -/

open Lean Elab Command
open Silmaril.Semantics.Brookes.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Regression

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence

public meta def auditAxioms : CommandElabM Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    ``Round.completed_pure,
    ``Round.completed_atomic,
    ``Round.completed_map,
    ``Machine.completed_once,
    ``Machine.completed_iterate,
    ``Machine.InfiniteRun.prefix_mono,
    ``Machine.InfiniteRun.prefix_runs,
    ``Machine.InfiniteRun.productive_or_eventually_silent,
    ``Machine.ObservationsLE.completed_le,
    ``Machine.ObservationsLE.noBehavior_of,
    ``Machine.parallel_steps_iff,
    ``Machine.parallel_finishes,
    ``Machine.completed_parallel,
    ``Machine.parallel_assoc_infinite,
    ``instruction_completed,
    ``completed_evalIter,
    ``completed_denote_iter,
    ``completed_denote_par,
    ``loading_agrees,
    ``loading_productive,
    ``loading_no_return,
    ``silent_agrees,
    ``silent_diverges,
    ``silent_not_productive,
    ``silent_no_return,
    ``finite_equality_loses_productivity,
    ``parallel_productive,
    ``parallel_no_pair,
    ``parallel_agrees,
    ``read_once_agrees,
    ``read_once_returns,
    ``returning_parallel_reads_before_write,
    ``held_acquire_no_behavior]
  let env ← getEnv
  for decl in declarations do
    unless env.contains decl do throwError "Missing audit declaration {decl}"
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"

run_cmd auditAxioms

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence
