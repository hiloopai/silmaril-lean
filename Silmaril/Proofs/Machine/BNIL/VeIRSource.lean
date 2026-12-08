module

public import Silmaril.Machine.BNIL.Defs

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL

/-- The live source frame, its return continuations, and the shared trial state. -/
structure SourceConfig where
  frame : Frame
  stack : List (Frame × Nat)
  state : State

inductive SourceStep where
  | next (config : SourceConfig)
  | returned (word : UInt64) (state : State)

-- The range loop carries its early-return value in the first component.
private abbrev LoopState := Option (UInt64 × State) × Frame × List (Frame × Nat) × State

private def sourceIteration (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (s : LoopState) : Except String (ForInStep LoopState) := do
  let mut frame := s.2.1
  let mut stack := s.2.2.1
  let mut state := s.2.2.2
  let some block := frame.func.blocks.find? (·.label == frame.pc) | throw "missing block"
  if frame.index == 0 then
    frame := {frame with vars := ← phiValues frame block}
  let value := eval frame.vars
  if let some stmt := block.body[frame.index]? then
    frame := {frame with index := frame.index + 1}
    match stmt with
    | .assign dst expr =>
      frame := {frame with vars := frame.vars.set! dst (some (← value expr))}
    | .load dst width endian expr =>
      let addr ← value expr
      checkAccess layout addr width
      let word ← loadBytes state.memory addr width endian
      state := {state with trace := state.trace.push ⟨tag, .load, addr, width, word⟩}
      frame := {frame with vars := frame.vars.set! dst (some word)}
    | .store width endian address expr =>
      let addr ← value address
      checkAccess layout addr width
      let word := mask (8 * width) (← value expr)
      state := ⟨storeBytes state.memory addr width endian word,
        state.trace.push ⟨tag, .store, addr, width, word⟩⟩
    | .call dst target argv =>
      stack := (frame, dst) :: stack
      frame ← entry p target (← argv.mapM value)
  else
    let jump (pc : Nat) : Frame := {frame with pc, prev := some frame.pc, index := 0}
    match block.term with
    | .br pc => frame := jump pc
    | .condBr cond yes no => frame := jump (if (← value cond) != 0 then yes else no)
    | .tailCall target argv => frame ← entry p target (← argv.mapM value)
    | .trap => throw "explicit trap"
    | .ret expr =>
      let word ← value expr
      match stack with
      | [] => return .done (some (word, state), frame, stack, state)
      | (caller, slot) :: rest =>
        stack := rest
        frame := {caller with vars := caller.vars.set! slot (some word)}
  return .yield (none, frame, stack, state)

/-- One iteration of the source interpreter. `veir_run_eq_sourceRun` connects
    this transition to the interpreter used by replay. -/
def sourceStep (p : Program) (layout : MemoryLayout) (tag : UInt64) (c : SourceConfig) :
    Except String SourceStep := do
  match ← sourceIteration p layout tag (none, c.frame, c.stack, c.state) with
  | .yield (_, frame, stack, state) => return .next ⟨frame, stack, state⟩
  | .done (some (word, state), _, _, _) => return .returned word state
  | .done (none, _, _, _) => throw "instruction budget exhausted"

/-- Nat recursion with the same instruction budget and early return as `BNIL.run`. -/
@[expose] def sourceRun (p : Program) (layout : MemoryLayout) (tag : UInt64) :
    Nat → SourceConfig → Except String (UInt64 × State)
  | 0, _ => .error "instruction budget exhausted"
  | fuel + 1, config => do
    match ← sourceStep p layout tag config with
    | .next next => sourceRun p layout tag fuel next
    | .returned value state => return (value, state)

private def loopResult (s : LoopState) : Except String (UInt64 × State) :=
  match s.1 with
  | some result => .ok result
  | none => .error "instruction budget exhausted"

private theorem sourceIteration_yield (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (before after : LoopState)
    (step : sourceIteration p layout tag before = .ok (.yield after)) : after.1 = none := by
  simp only [sourceIteration, bind, Except.bind, pure, Except.pure] at step
  repeat' first | (cases step <;> rfl) | split at step

private theorem sourceForIn_eq (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (indices : List Nat) (c : SourceConfig) :
    (forIn indices (none, c.frame, c.stack, c.state) (fun _ => sourceIteration p layout tag) >>=
      loopResult) = sourceRun p layout tag indices.length c := by
  induction indices generalizing c with
  | nil => rfl
  | cons _ rest ih =>
    rw [List.forIn_cons, List.length_cons, sourceRun]
    simp only [sourceStep, bind, Except.bind]
    cases h : sourceIteration p layout tag (none, c.frame, c.stack, c.state) with
    | error _ => rfl
    | ok step =>
      cases step with
      | done result =>
        rcases result with ⟨result, _, _, _⟩
        cases result with
        | none => rfl
        | some result => cases result; rfl
      | yield result =>
        rcases result with ⟨pending, frame, stack, state⟩
        have absent := sourceIteration_yield p layout tag _ _ h
        change pending = none at absent
        subst pending
        exact ih ⟨frame, stack, state⟩

/-- Checked equivalence between the original for-loop interpreter and a
    structurally recursive evaluator suitable for induction on source fuel. -/
theorem veir_run_eq_sourceRun (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (id : Nat) (args : List UInt64) (initial : State) (fuel : Nat) :
    run p layout tag id args initial fuel = (do
      unless layout.valid do throw "invalid memory layout"
      let frame ← entry p id args
      sourceRun p layout tag fuel ⟨frame, [], initial⟩) := by
  unfold run
  by_cases valid : layout.valid = true
  · simp only [valid, ite_true]
    cases entered : entry p id args with
    | error _ => rfl
    | ok frame =>
      simp only [bind, Except.bind]
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      have count : (List.range' 0 ([:fuel] : Std.Legacy.Range).size 1).length = fuel := by
        simp [Std.Legacy.Range.size]
      conv => rhs; rw [← count]
      rw [← sourceForIn_eq p layout tag _ ⟨frame, [], initial⟩]
      simp only [bind, Except.bind]
      congr 1
      funext s
      unfold loopResult
      cases s.1 <;> rfl
  · simp only [valid, Bool.false_eq_true, ite_false]
    rfl

/-- Source transitions preserve the trace or append the single event for a
    completed memory operation. Return, branch, and activation changes preserve it. -/
theorem veir_sourceStep_trace (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (c : SourceConfig) (step : SourceStep)
    (h : sourceStep p layout tag c = .ok step) :
    let state := match step with
      | .next next => next.state
      | .returned _ state => state
    state.trace = c.state.trace ∨ ∃ event, state.trace = c.state.trace.push event := by
  simp only [sourceStep, bind, Except.bind] at h
  generalize run : sourceIteration p layout tag (none, c.frame, c.stack, c.state) = iter at h
  cases iter with
  | error _ => cases h
  | ok iter =>
    simp only [sourceIteration, bind, Except.bind, pure, Except.pure] at run
    repeat' first
      | (cases run <;> cases h <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)
      | split at run

theorem veir_sourceStep_return_trace (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (c : SourceConfig) (word : UInt64) (state : State)
    (h : sourceStep p layout tag c = .ok (.returned word state)) : state.trace = c.state.trace := by
  simp only [sourceStep, bind, Except.bind] at h
  generalize run : sourceIteration p layout tag (none, c.frame, c.stack, c.state) = iter at h
  cases iter with
  | error _ => cases h
  | ok iter =>
    simp only [sourceIteration, bind, Except.bind, pure, Except.pure] at run
    repeat' first | (cases run <;> cases h <;> rfl) | split at run

/-- A successful invocation can never shorten the trace it inherited. -/
theorem veir_sourceRun_trace_mono (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (fuel : Nat) (c : SourceConfig) (value : UInt64) (state : State)
    (h : sourceRun p layout tag fuel c = .ok (value, state)) :
    c.state.trace.size ≤ state.trace.size := by
  induction fuel generalizing c with
  | zero => simp [sourceRun] at h
  | succ fuel ih =>
    simp only [sourceRun, bind, Except.bind] at h
    cases stepped : sourceStep p layout tag c with
    | error _ => rw [stepped] at h; cases h
    | ok step =>
      have traces := veir_sourceStep_trace p layout tag c step stepped
      rw [stepped] at h
      cases step with
      | returned word final =>
        cases Except.ok.inj h
        obtain trace | ⟨event, trace⟩ := traces
        · rw [trace]; exact Nat.le_refl _
        · rw [trace, Array.size_push]; omega
      | next next =>
        apply Nat.le_trans _ (ih next h)
        obtain trace | ⟨event, trace⟩ := traces
        · rw [trace]; exact Nat.le_refl _
        · rw [trace, Array.size_push]; omega

/-- A prefix of an invocation that has neither returned nor trapped. -/
inductive SourceSteps (p : Program) (layout : MemoryLayout) (tag : UInt64) :
    SourceConfig → Nat → SourceConfig → Prop
  | refl (c : SourceConfig) : SourceSteps p layout tag c 0 c
  | next {c mid last : SourceConfig} {n : Nat}
      (one : sourceStep p layout tag c = .ok (.next mid)) (rest : SourceSteps p layout tag mid n last) :
      SourceSteps p layout tag c (n + 1) last

theorem SourceSteps.trace_mono {p : Program} {layout : MemoryLayout} {tag : UInt64}
    {first last : SourceConfig} {count : Nat} (steps : SourceSteps p layout tag first count last) :
    first.state.trace.size ≤ last.state.trace.size := by
  induction steps with
  | refl => exact Nat.le_refl _
  | next one _ ih =>
    apply Nat.le_trans _ ih
    obtain eq | ⟨_, eq⟩ := veir_sourceStep_trace _ _ _ _ _ one
    · rw [eq]; exact Nat.le_refl _
    · rw [eq, Array.size_push]; omega

/-- A successful invocation reaches a return after fewer running transitions
    than its original source instruction budget. -/
theorem veir_sourceRun_return_prefix (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (fuel : Nat) (c : SourceConfig) (word : UInt64) (state : State)
    (h : sourceRun p layout tag fuel c = .ok (word, state)) :
    ∃ n last, n < fuel ∧ SourceSteps p layout tag c n last ∧
      sourceStep p layout tag last = .ok (.returned word state) := by
  induction fuel generalizing c with
  | zero => cases h
  | succ fuel ih =>
    simp only [sourceRun, bind, Except.bind] at h
    cases stepped : sourceStep p layout tag c with
    | error _ => rw [stepped] at h; cases h
    | ok step =>
      rw [stepped] at h
      cases step with
      | returned word final =>
        cases Except.ok.inj h
        exact ⟨0, c, Nat.zero_lt_succ _, .refl _, stepped⟩
      | next next =>
        obtain ⟨n, last, more, prefixSteps, returned⟩ := ih next h
        exact ⟨n + 1, last, Nat.succ_lt_succ more, .next stepped prefixSteps, returned⟩

/-- A non-budget error in the recursive evaluator occurs at a real source
    transition after fewer than `fuel` successful running transitions. -/
theorem veir_sourceRun_error_prefix (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (fuel : Nat) (c : SourceConfig) (msg : String) (semantics : msg ≠ "instruction budget exhausted")
    (h : sourceRun p layout tag fuel c = .error msg) :
    ∃ n last, n < fuel ∧ SourceSteps p layout tag c n last ∧ sourceStep p layout tag last = .error msg := by
  induction fuel generalizing c with
  | zero => cases h; contradiction
  | succ fuel ih =>
    simp only [sourceRun, bind, Except.bind] at h
    cases stepped : sourceStep p layout tag c with
    | error error =>
      rw [stepped] at h
      cases h
      exact ⟨0, c, Nat.zero_lt_succ _, .refl _, stepped⟩
    | ok step =>
      rw [stepped] at h
      cases step with
      | returned _ _ => cases h
      | next next =>
        obtain ⟨n, last, more, prefixSteps, trapped⟩ := ih next h
        exact ⟨n + 1, last, Nat.succ_lt_succ more, .next stepped prefixSteps, trapped⟩

/-- The first trace overflow in an invocation is a single append from exactly
    `capacity` events. A successful return does not itself append an event. -/
theorem veir_sourceRun_overflow_prefix (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (capacity fuel : Nat) (c : SourceConfig) (value : UInt64) (state : State)
    (before : c.state.trace.size ≤ capacity) (after : capacity < state.trace.size)
    (h : sourceRun p layout tag fuel c = .ok (value, state)) :
    ∃ n last next, n < fuel ∧ SourceSteps p layout tag c n last ∧
      last.state.trace.size = capacity ∧
      sourceStep p layout tag last = .ok (.next next) ∧ next.state.trace.size = capacity + 1 := by
  induction fuel generalizing c with
  | zero => cases h
  | succ fuel ih =>
    simp only [sourceRun, bind, Except.bind] at h
    cases stepped : sourceStep p layout tag c with
    | error _ => rw [stepped] at h; cases h
    | ok step =>
      rw [stepped] at h
      cases step with
      | returned _ _ =>
        cases Except.ok.inj h
        have trace := veir_sourceStep_return_trace p layout tag c _ _ stepped
        rw [trace] at after
        omega
      | next mid =>
        by_cases fits : mid.state.trace.size ≤ capacity
        · obtain ⟨n, last, next, more, prefixSteps, full, event, overflow⟩ := ih mid fits h
          exact ⟨n + 1, last, next, Nat.succ_lt_succ more, .next stepped prefixSteps, full, event, overflow⟩
        · obtain same | ⟨_, appended⟩ := veir_sourceStep_trace p layout tag c (.next mid) stepped
          · change mid.state.trace = c.state.trace at same
            rw [same] at fits
            exact False.elim (fits before)
          · change mid.state.trace = c.state.trace.push _ at appended
            have sizes := congrArg Array.size appended
            rw [Array.size_push] at sizes
            exact ⟨0, c, mid, Nat.zero_lt_succ _, .refl _, by omega, stepped, by omega⟩

/-- List recursion for a trial, preserving the ordered return prefix and
    restarting the instruction budget at every invocation. -/
@[expose] def sourceInvocations (p : Program) (layout : MemoryLayout) (fuel : Nat) :
    List Invocation → RunResult → Except String RunResult
  | [], partialResult => .ok partialResult
  | call :: calls, partialResult => do
    let (word, next) ← run p layout call.tag call.target call.args partialResult.state fuel
    sourceInvocations p layout fuel calls ⟨partialResult.returns.push word, next⟩

private def invokeIteration (p : Program) (layout : MemoryLayout) (fuel : Nat)
    (call : Invocation) (acc : State × Array UInt64) : Except String (ForInStep (State × Array UInt64)) := do
  let (word, next) ← run p layout call.tag call.target call.args acc.1 fuel
  return .yield (next, acc.2.push word)

private theorem invocationForIn_eq (p : Program) (layout : MemoryLayout) (fuel : Nat)
    (calls : List Invocation) (acc : RunResult) :
    (do
      let (state, returns) ← forIn calls (acc.state, acc.returns) (invokeIteration p layout fuel)
      pure (⟨returns, state⟩ : RunResult)) = sourceInvocations p layout fuel calls acc := by
  induction calls generalizing acc with
  | nil => cases acc; rfl
  | cons call calls ih =>
    rw [List.forIn_cons, sourceInvocations]
    simp only [invokeIteration, bind, Except.bind]
    cases h : run p layout call.tag call.target call.args acc.state fuel with
    | error _ => rfl
    | ok res =>
      rcases res with ⟨word, next⟩
      exact ih ⟨acc.returns.push word, next⟩

/-- A source trial can be proved correct by ordinary induction on its
    invocations. This equivalence includes errors and the empty trial. -/
theorem veir_runInvocations_eq_sourceInvocations (p : Program) (layout : MemoryLayout)
    (calls : List Invocation) (initial : State) (fuel : Nat) :
    runInvocations p layout calls initial fuel = (do
      unless layout.valid do throw "invalid memory layout"
      sourceInvocations p layout fuel calls ⟨#[], initial⟩) := by
  unfold runInvocations
  by_cases valid : layout.valid = true
  · simp only [valid, ite_true]
    exact invocationForIn_eq p layout fuel calls ⟨#[], initial⟩
  · simp only [valid, Bool.false_eq_true, ite_false]
    rfl

end Silmaril.Proofs.Machine.BNIL.VeIRSound
