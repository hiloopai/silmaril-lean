module

public import Silmaril.Logic.Milawa.Level9.Forward.Defs
public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs
import Silmaril.Logic.Milawa.Level8.Mixed.Thms
import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.Inference.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Thms

public section

namespace Silmaril.Milawa.Level9.Forward.Proofs

open Level8 (Trace Hypbox)

private theorem traceChecks {ctx : Context} {trace : Trace} (ok : traceOk ctx trace = true) :
    trace.guard ctx = true ∧ trace.header.iffp = true ∧ trace.header.box = ⟨[], []⟩ ∧
      trace.forced = [] := by
  simpa only [traceOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using ok

private theorem lhs_atbl {ctx : Context} {traces : List Trace}
    (guards : traces.all (traceOk ctx) = true) :
    (traces.map (·.header.lhs)).all (Level8.termAtbl ctx) = true := by
  simp only [List.all_eq_true, List.mem_map]
  rintro _ ⟨trace, mem, rfl⟩
  exact ((Level8.header_atbl_iff ctx trace.header).mp
    (Trace.guard_header (traceChecks (List.all_eq_true.mp guards trace mem)).1)).2.1

theorem restoreChecked {ctx : Context} (ready : Level8.Wrapper.SourceContext ctx)
    {traces : List Trace} {done : List Term} {residual : Level1.Appeal} {initial : Formula}
    (guards : traces.all (traceOk ctx) = true) (doneWF : done.all (Level8.termAtbl ctx) = true)
    (initialEq : Level8.clause ((traces.map (·.header.rhs)).reverse ++ done) = some initial)
    (accepted : Level1.level.Accepts ctx residual initial) :
    ∃ goal proof, ClauseRewrite.stateGoal (traces.map (·.header.lhs)) done = some goal ∧
      restore ctx done residual traces = some proof ∧ Level1.level.Accepts ctx proof goal := by
  induction traces generalizing done with
  | nil => exact ⟨initial, residual, initialEq, rfl, accepted⟩
  | cons trace todo ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp guards
    obtain ⟨guard, mode, empty, forced⟩ := traceChecks head
    obtain ⟨_, lhsWF, rhsWF⟩ := (Level8.header_atbl_iff ctx trace.header).mp (Trace.guard_header guard)
    let box : Hypbox := ⟨todo.map (·.header.lhs), done⟩
    let step : Level8.CcStep := ⟨trace.header.lhs, box, .rewrite trace⟩
    have boxWF : box.atbl ctx = true := Bool.and_eq_true_iff.mpr ⟨lhs_atbl tail, doneWF⟩
    have nextInitial : Level8.clause ((todo.map (·.header.rhs)).reverse ++
        (trace.header.rhs :: done)) = some initial := by
      simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        using initialEq
    obtain ⟨nextGoal, next, state, restored, nextOK⟩ :=
      ih (done := trace.header.rhs :: done) tail (Bool.and_eq_true_iff.mpr ⟨rhsWF, doneWF⟩) nextInitial
    rw [ClauseRewrite.stateGoal_next, Option.some.injEq] at state
    subst nextGoal
    let arities := Level8.Mixed.traceArities_of_context ready
    obtain ⟨related, compiled, relatedOK⟩ := Trace.compile_accepted (forced := []) guard arities
      (Level8.Mixed.trace_facts_of_guard ready guard) (by simp) (by simp [forced])
    have plain : Level1.level.Accepts ctx related
        (Level8.relation true trace.header.lhs trace.header.rhs) := by
      simpa [Trace.formula, Level8.TraceHeader.formula, mode, empty, Hypbox.formula,
        Level8.clause, Level8.under] using relatedOK
    have lifted := Level8.Inference.add_hypbox box.formula (Level8.hypbox_formed boxWF) plain
    have residualOK : Level1.level.Accepts ctx next (Level8.under (Level8.clause box.left)
        (Level1.disjoin (Level8.literal trace.header.rhs) (box.right.map Level8.literal))) := by
      cases h : Level8.clause box.left <;>
        simpa [ClauseRewrite.resultGoal, ClauseRewrite.prependDisjunct, Level8.under, box, h,
          show ClauseRewrite.literal = Level8.literal from rfl,
          show ClauseRewrite.clause box.left = Level8.clause box.left from rfl] using nextOK
    have output := Level8.CcStep.transport_residual (step := step) arities.iff lhsWF rhsWF boxWF
      (Level8.Mixed.literal_substitution_facts ready) lifted residualOK
    refine ⟨step.originalGoal, _, ?_, ?_, output⟩
    · change some (ClauseRewrite.originalGoal trace.header.lhs ⟨box.left, box.right⟩) =
        some step.originalGoal
      cases h : Level8.clause box.right <;>
        simp [ClauseRewrite.originalGoal, ClauseRewrite.appendDisjunct, Level8.CcStep.originalGoal,
          step, h, show ClauseRewrite.clause box.right = Level8.clause box.right from rfl] <;> rfl
    · simp [restore, restored, compiled, step, box]

end Silmaril.Milawa.Level9.Forward.Proofs
