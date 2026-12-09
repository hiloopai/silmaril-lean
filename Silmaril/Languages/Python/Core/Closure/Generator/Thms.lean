module

public import Silmaril.Languages.Python.Core.Closure.Generator.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Generator.Projection

public section

namespace Silmaril.Languages.Python.Core.Closure.Generator

/-- A reached generator prefix projects exactly when each checked request
projects. The state includes the suspended instruction suffix on yield. -/
theorem run_project {H K Error : Type} (project : H → K)
    (first : H → Request → EStateM.Result Error H Reply)
    (second : K → Request → EStateM.Result Error K Reply)
    (agrees : ∀ heap request,
      projectReply project (first heap request) = second (project heap) request)
    (fuel : Nat) (frame : Frame) (heap : H) :
    (run first fuel frame heap).map id project = run second fuel frame (project heap) :=
  Proofs.Languages.Python.Core.Closure.Generator.run_project project first second agrees fuel frame heap

/-- A loop yield commits exactly the suffix after that yield. In particular,
when the suffix is empty the next decision clears it without pulling; only
then can the next decision request another item from the same cursor. -/
theorem decide_loop_yield (frame : Frame) (loop : Loop) (operand : Read)
    (rest : List Step) (value : Local) (read : frame.read operand = .ok value) :
    decide { frame with loop := some { loop with pending := some (.yieldValue operand :: rest) } } =
      .ok (.yielded value { frame with loop := some { loop with pending := some rest } }) := by
  have reached : ({ frame with loop := some { loop with pending := some (.yieldValue operand :: rest) } }).read operand = .ok value := by
    cases operand <;> exact read
  simp only [decide, decideStep, reached]
  rfl

theorem decide_loop_suffix_finished (frame : Frame) (loop : Loop) :
    decide { frame with loop := some { loop with pending := some [] } } =
      .ok (.proceed { frame with loop := some { loop with pending := none } }) := rfl

/-- Yield suspends inside the loop, after the reached operand and before
any suffix effects or the next guard read. -/
theorem decide_while_yield (frame : Frame) (left right operand : Read) (body suffix : List Step)
    (rest : List Clause) (value : Local)
    (noRange : frame.loop = none) (read : frame.read operand = .ok value) :
    decide { frame with pending := .whileSuffix left right body (.yieldValue operand :: suffix) :: rest } =
      .ok (.yielded value { frame with pending := .whileSuffix left right body suffix :: rest }) := by
  cases frame with
  | mk locals pending loop resumeSlot =>
    cases noRange
    simp only [decide, decideStep]
    have reached : (Frame.mk locals (.whileSuffix left right body (.yieldValue operand :: suffix) :: rest)
        none resumeSlot).read operand = .ok value := by cases operand <;> exact read
    simp only [reached]
    rfl

/-- Completing the body restores the test, not a saved test result. -/
theorem decide_while_retest (frame : Frame) (left right : Read) (body : List Step) (rest : List Clause)
    (noRange : frame.loop = none) :
    decide { frame with pending := .whileSuffix left right body [] :: rest } =
      .ok (.proceed { frame with pending := .whileLess left right body :: rest }) := by
  simp [decide, noRange]

/-- A successful yield expression saves the target without writing it. -/
theorem decide_yieldAssign (frame continuation : Frame) (target : Nat) (operand : Read)
    (value : Local) (read : frame.read operand = .ok value) :
    decideStep frame continuation (.yieldAssign target operand) =
      .ok (.yielded value { continuation with resumeSlot := some target }) := by
  simp only [decideStep, read]
  rfl

theorem resumeNext_clears_target (frame reached : Frame) (resumed : frame.resumeNext = .ok reached) :
    reached.resumeSlot = none := by
  cases pending : frame.resumeSlot with
  | none =>
    have equal : frame = reached := by simpa [Frame.resumeNext, pending] using resumed
    exact equal ▸ pending
  | some slot =>
    by_cases valid : slot < frame.locals.length
    · have h : { frame with locals := frame.locals.set slot (some .none), resumeSlot := none } = reached := by
        simpa [Frame.resumeNext, pending, Frame.write, valid] using resumed
      rw [← h]
    · simp [Frame.resumeNext, pending, Frame.write, valid] at resumed

/-- The resume-input store does not change the loop cursor or its exact suffix. -/
theorem resumeNext_control (frame reached : Frame) (resumed : frame.resumeNext = .ok reached) :
    reached.pending = frame.pending ∧ reached.loop = frame.loop := by
  cases pending : frame.resumeSlot with
  | none =>
    have equal : frame = reached := by simpa [Frame.resumeNext, pending] using resumed
    subst reached
    exact ⟨rfl, rfl⟩
  | some slot =>
    by_cases valid : slot < frame.locals.length
    · have h : { frame with locals := frame.locals.set slot (some .none), resumeSlot := none } = reached := by
        simpa [Frame.resumeNext, pending, Frame.write, valid] using resumed
      rw [← h]
      exact ⟨rfl, rfl⟩
    · simp [Frame.resumeNext, pending, Frame.write, valid] at resumed

end Silmaril.Languages.Python.Core.Closure.Generator
