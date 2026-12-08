module

public import Silmaril.Machine.BNIL.Defs

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL

abbrev Stack := List (Frame × Nat)

/-- The two ways a single iteration of the source loop can succeed. An
    exception, including a semantic trap, propagates separately. -/
inductive SourceStep where
  | next (frame : Frame) (stack : Stack) (state : State)
  | done (word : UInt64) (state : State)

/-- The input frame is after phi processing and before incrementing the index.
    A call saves the incremented frame. -/
def stepStmt (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (f : Frame) (stack : Stack) (state : State) (stmt : Stmt) : Except String SourceStep := do
  let next := {f with index := f.index + 1}
  let value := eval f.vars
  match stmt with
  | .assign dst expr =>
    return .next {next with vars := f.vars.set! dst (some (← value expr))} stack state
  | .load dst width endian expr =>
    let addr ← value expr
    checkAccess layout addr width
    let word ← loadBytes state.memory addr width endian
    let after := {state with trace := state.trace.push ⟨tag, .load, addr, width, word⟩}
    return .next {next with vars := f.vars.set! dst (some word)} stack after
  | .store width endian address expr =>
    let addr ← value address
    checkAccess layout addr width
    let word := mask (8 * width) (← value expr)
    return .next next stack ⟨storeBytes state.memory addr width endian word,
      state.trace.push ⟨tag, .store, addr, width, word⟩⟩
  | .call dst target argv =>
    return .next (← entry p target (← argv.mapM value)) ((next, dst) :: stack) state

/-- Tail calls retain the stack. A return to a caller updates its saved slot. -/
def stepTerm (p : Program) (f : Frame) (stack : Stack) (state : State)
    (term : Term) : Except String SourceStep := do
  let jump (pc : Nat) : Frame := {f with pc, prev := some f.pc, index := 0}
  let value := eval f.vars
  match term with
  | .br pc => return .next (jump pc) stack state
  | .condBr cond yes no =>
    return .next (jump (if (← value cond) != 0 then yes else no)) stack state
  | .tailCall target argv => return .next (← entry p target (← argv.mapM value)) stack state
  | .trap => throw "explicit trap"
  | .ret expr =>
    let word ← value expr
    match stack with
    | [] => return .done word state
    | (caller, slot) :: rest =>
      return .next {caller with vars := caller.vars.set! slot (some word)} rest state

def sourceStep (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (f : Frame) (stack : Stack) (state : State) : Except String SourceStep := do
  let some block := f.func.blocks.find? (·.label == f.pc) | throw "missing block"
  let current ← if f.index == 0 then pure {f with vars := ← phiValues f block} else pure f
  if let some stmt := block.body[current.index]? then
    stepStmt p layout tag current stack state stmt
  else
    stepTerm p current stack state block.term

/-- The remaining source budget counts statements and terminators, including
    in callees. Processing phis costs no additional source step. -/
def sourceRun (p : Program) (layout : MemoryLayout) (tag : UInt64) :
    Nat → Frame → Stack → State → Except String (UInt64 × State)
  | 0, _, _, _ => .error "instruction budget exhausted"
  | fuel + 1, f, stack, state => do
    match ← sourceStep p layout tag f stack state with
    | .next next rest after => sourceRun p layout tag fuel next rest after
    | .done word after => return (word, after)

private abbrev Answer := UInt64 × State
private abbrev LoopState := Option Answer × Frame × Stack × State

private def finishRun (s : LoopState) : Except String Answer :=
  match s.1 with
  | some result => pure result
  | none => throw "instruction budget exhausted"

private theorem run_loop (p : Program) (layout : MemoryLayout) (tag : UInt64)
    (body : Nat → LoopState → Except String (ForInStep LoopState))
    (hbody : ∀ (n : Nat) (f : Frame) (stack : Stack) (state : State)
        (k : LoopState → Except String Answer),
      (body n (none, f, stack, state) >>= fun
        | .done out => finishRun out
        | .yield next => k next) =
      (sourceStep p layout tag f stack state >>= fun
        | .done word after => pure (word, after)
        | .next next rest after => k (none, next, rest, after)))
    (start fuel : Nat) (f : Frame) (stack : Stack) (state : State) :
    (forIn (List.range' start fuel) (none, f, stack, state) body >>= finishRun) =
      sourceRun p layout tag fuel f stack state := by
  induction fuel generalizing start f stack state with
  | zero => rfl
  | succ fuel ih =>
    rw [List.range'_succ, List.forIn_cons, bind_assoc, sourceRun]
    have h := hbody start f stack state
      (fun next => forIn (List.range' (start + 1) fuel) next body >>= finishRun)
    refine Eq.trans ?_ (h.trans ?_)
    · cases body start (none, f, stack, state) with
      | error => rfl
      | ok out => cases out <;> rfl
    · cases sourceStep p layout tag f stack state with
      | error => rfl
      | ok result =>
        cases result with
        | done => rfl
        | next => exact ih _ _ _ _

theorem run_eq (p : Program) (layout : MemoryLayout) (tag : UInt64) (id : Nat)
    (args : List UInt64) (initial : State) (fuel : Nat) (valid : layout.valid = true) :
    run p layout tag id args initial fuel =
      (entry p id args >>= fun f => sourceRun p layout tag fuel f [] initial) := by
  simp only [run, valid, ite_true, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  congr 1
  funext f
  refine Eq.trans (congrArg (Bind.bind _) (show _ = finishRun from ?_)) ?_
  · funext s
    unfold finishRun
    cases s.1 <;> rfl
  refine run_loop p layout tag _ ?_ 0 fuel f [] initial
  intro n frame stack state k
  simp only [sourceStep, pure_bind]
  cases frame.func.blocks.find? (·.label == frame.pc) with
  | none => rfl
  | some block =>
    dsimp only
    split <;> try (rw [bind_assoc, bind_assoc]; congr 1; funext vars)
    all_goals
      cases block.body[frame.index]? with
      | some stmt =>
        cases stmt <;> simp only [stepStmt, bind_assoc, pure_bind]
      | none =>
        cases block.term <;> simp only [stepTerm, bind_assoc, pure_bind] <;>
          first | rfl | cases stack <;> simp only [pure_bind, finishRun]

private abbrev CallsState := State × Array UInt64

private def callBody (p : Program) (layout : MemoryLayout) (fuel : Nat)
    (call : Invocation) (acc : CallsState) : Except String (ForInStep CallsState) := do
  let (word, next) ← run p layout call.tag call.target call.args acc.1 fuel
  return .yield (next, acc.2.push word)

private def finishCalls (out : CallsState) : Except String RunResult :=
  pure ⟨out.2, out.1⟩

private theorem runInvocations_loop (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (initial : State) (fuel : Nat) (valid : layout.valid = true) :
    runInvocations p layout calls initial fuel =
      (forIn calls (initial, #[]) (callBody p layout fuel) >>= finishCalls) := by
  simp only [runInvocations, valid, ite_true]
  rfl

private theorem calls_append (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (initial : State) (fuel : Nat) (before acc : Array UInt64) :
    (forIn calls (initial, before ++ acc) (callBody p layout fuel) >>= finishCalls) =
    (do
      let rest ← forIn calls (initial, acc) (callBody p layout fuel) >>= finishCalls
      return {rest with returns := before ++ rest.returns}) := by
  induction calls generalizing initial acc with
  | nil => rfl
  | cons call calls ih =>
    rw [List.forIn_cons, List.forIn_cons]
    unfold callBody
    cases run p layout call.tag call.target call.args initial fuel with
    | error => rfl
    | ok result =>
      obtain ⟨word, next⟩ := result
      simp only [Array.push_append]
      exact ih next (acc.push word)

/-- The empty invocation list preserves the initial state. -/
theorem runInvocations_nil (p : Program) (layout : MemoryLayout) (initial : State) (fuel : Nat)
    (valid : layout.valid = true) :
    runInvocations p layout [] initial fuel = .ok ⟨#[], initial⟩ := by
  rw [runInvocations_loop p layout [] initial fuel valid]
  rfl

/-- Each invocation gets a fresh instruction budget, and receives exactly
    the previous invocation's memory and ordered trace. -/
theorem runInvocations_cons (p : Program) (layout : MemoryLayout) (call : Invocation)
    (calls : List Invocation) (initial : State) (fuel : Nat) (valid : layout.valid = true) :
    runInvocations p layout (call :: calls) initial fuel =
    (do
      let (word, next) ← run p layout call.tag call.target call.args initial fuel
      let rest ← runInvocations p layout calls next fuel
      return {rest with returns := #[word] ++ rest.returns}) := by
  rw [runInvocations_loop p layout _ initial fuel valid, List.forIn_cons]
  unfold callBody
  cases run p layout call.tag call.target call.args initial fuel with
  | error => rfl
  | ok result =>
    obtain ⟨word, next⟩ := result
    have h := calls_append p layout calls next fuel #[word] #[]
    rw [← runInvocations_loop p layout calls next fuel valid, Array.append_empty] at h
    exact h

end Silmaril.Proofs.Machine.BNIL.Simulation
