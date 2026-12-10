module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Examples.Defs

public section

namespace Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Examples

open Silmaril.SSA.LambdaRTL
open Silmaril.SSA.LambdaRTL.Version.Equivalence Silmaril.SSA.LambdaRTL.Version.Equivalence.Examples

theorem increment_returns : Structured.Returns part incrementLoop input (5, .word 1) := by
  let after := upd (upd (upd input 1 (.word 0)) 2 (.word 0)) 0 (.word 1)
  let finalStore := upd (upd after 1 (.word 0)) 2 (.word 1)
  refine ⟨(5, .word 1, finalStore), ?_, rfl⟩
  refine ⟨(4, .word 0, input), rfl, Structured.Repeat.again (q := (.word 0, after)) ?_ ?_⟩
  · exact ⟨.word 0, Part.mem_some _, .inl (.word 0), Part.mem_some _, .word 1, Part.mem_some _, rfl⟩
  · exact .done ⟨.word 1, Part.mem_some _, .inr (.word 1), Part.mem_some _, rfl⟩ (by decide)

theorem increment_lexical : incrementLoop.evalSSA part input = Part.none := by
  simp [incrementLoop, Loop.Region.evalSSA, Op.eval, Val.eval, upd, part, model, input,
    Loop.routeSSA, Part.pure_eq_some]

theorem forever_none : Structured.execute part forever input = Part.none := by
  rw [Structured.execute_eq_evalObs, Loop.Region.evalObs_eq_evalSSA part (by simp [forever,
    Loop.Region.NoClobber, Loop.Region.fv, Val.fv])]
  simp [forever, Loop.Region.evalSSA, Val.eval, upd, Loop.routeSSA, Part.pure_eq_some]

end Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Examples
