module

public import Silmaril.Proofs.Machine.BNIL.Run
public import Silmaril.Proofs.Machine.BNIL.Boot

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation
open Silmaril.Machine.BNIL VeIR.Plan
open VeIRCore (decodeWire expectedSnapshot)

variable {c : Config} {h : Heap} {s : State} {rets : List UInt64}
  {calls : List Invocation} {inv : Invocation} {fuel : Nat} {result : RunResult} {msg : String}

private theorem suffix {i : Nat} (eq : c.calls.drop i = inv :: calls) :
    c.calls[i]? = some inv ∧ c.calls.drop (i+1) = calls := by
  constructor
  · have h : (c.calls.drop i)[0]? = some inv := by rw [eq]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at h
    exact h
  · simpa using congrArg (List.drop 1) eq

/-- A trace bound on a successful invocation list covers every prefix, even
    when invocations have different tags or call the same function. -/
theorem calls_ok (ok : Checked c) (world : World c h s rets)
    (len : rets.length ≤ c.calls.length) (split : c.calls.drop rets.length = calls)
    (ran : runInvocations c.p c.layout calls s fuel = .ok result)
    (room : result.state.trace.size ≤ c.capacity) :
    ∃ words, BPath c.size (graph c) (invokeLabel rets.length) h words
        (calls.length * (1 + 5 * fuel) + 1) ∧
      words.length = c.output ∧ decodeWire c.layout c.calls c.capacity words =
        .ok (false, rets.toArray ++ result.returns,
          expectedSnapshot c.layout result.state.memory, result.state.trace) := by
  induction calls generalizing result h s rets with
  | nil =>
    rw [runInvocations_nil _ _ _ _ ok.valid] at ran
    cases ran
    have length := congrArg List.length split
    simp only [List.length_drop, List.length_nil] at length
    have same : rets.length = c.calls.length := by omega
    obtain ⟨words, done, arity, decoded⟩ := finish_sound world same ok.small
    refine ⟨words, ?_, arity, ?_⟩
    · simp only [same, List.length_nil, Nat.zero_mul]
      exact .ret (finish_mem c) done
    · simpa only [Array.append_empty] using decoded
  | cons inv calls ih =>
    obtain ⟨get, rest⟩ := suffix split
    obtain ⟨f, b, vars, entered, entryEq, live, current, beginPath⟩ :=
      start ok get world rfl
    rw [runInvocations_cons _ _ _ _ _ _ ok.valid] at ran
    cases first : run c.p c.layout inv.tag inv.target inv.args s fuel with
    | error => rw [first] at ran; contradiction
    | ok pair =>
      obtain ⟨x, after⟩ := pair
      rw [first] at ran
      cases tail : runInvocations c.p c.layout calls after fuel with
      | error => simp [bind, Except.bind, tail] at ran
      | ok last =>
        simp only [bind, Except.bind, pure, Except.pure, tail, Except.ok.injEq] at ran
        subst result
        change last.state.trace.size ≤ c.capacity at room
        have fits := Nat.le_trans (runInvocations_trace ok.valid tail).mono room
        rw [run_eq _ _ _ _ _ _ _ ok.valid, entryEq] at first
        obtain ⟨mid, next, step⟩ := sourceRun_ok ok live get current rfl first fits
        have lt := (List.getElem?_eq_some_iff.mp get).choose
        obtain ⟨words, path, arity, decoded⟩ := ih next (by simpa) (by simpa using rest) tail room
        refine ⟨words, ?_, arity, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at path
          have path' := (beginPath.trans step) words _ path
          exact path'.mono (by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
        · simpa [Array.append_assoc] using decoded

/-- Earlier invocations can contribute at most one event per source step.
    On failure, no post-error state is available for comparison. -/
theorem calls_trap (ok : Checked c) (world : World c h s rets)
    (split : c.calls.drop rets.length = calls)
    (ran : runInvocations c.p c.layout calls s fuel = .error msg)
    (semantic : msg ≠ "instruction budget exhausted")
    (room : s.trace.size + calls.length * fuel ≤ c.capacity) :
    ∃ words, BPath c.size (graph c) (invokeLabel rets.length) h words
        (calls.length * (1 + 5 * fuel) + 1) ∧
      words.length = c.output ∧ ∃ returns bytes events,
        decodeWire c.layout c.calls c.capacity words = .ok (true, returns, bytes, events) := by
  induction calls generalizing h s rets with
  | nil => rw [runInvocations_nil _ _ _ _ ok.valid] at ran; contradiction
  | cons inv calls ih =>
    obtain ⟨get, rest⟩ := suffix split
    obtain ⟨f, b, vars, entered, entryEq, live, current, beginPath⟩ :=
      start ok get world rfl
    rw [List.length_cons, Nat.add_mul, Nat.one_mul] at room
    rw [runInvocations_cons _ _ _ _ _ _ ok.valid] at ran
    cases first : run c.p c.layout inv.tag inv.target inv.args s fuel with
    | error e =>
      rw [first] at ran
      cases ran
      rw [run_eq _ _ _ _ _ _ _ ok.valid, entryEq] at first
      obtain ⟨out, step⟩ := sourceRun_trap ok live get current rfl first semantic (by omega)
      obtain ⟨words, done, arity, decoded⟩ := trapped_sound c out ok.small
      refine ⟨words, ?_, arity, decoded⟩
      have path := (beginPath.trans step) words 1 (.ret (trapped_mem c) done)
      exact path.mono (by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
    | ok pair =>
      obtain ⟨x, after⟩ := pair
      rw [first] at ran
      cases tail : runInvocations c.p c.layout calls after fuel with
      | ok => simp [bind, Except.bind, tail, pure, Except.pure] at ran
      | error e =>
        simp only [bind, Except.bind, tail, Except.error.injEq] at ran
        subst e
        have growth := (run_trace ok.valid first).bounded
        rw [run_eq _ _ _ _ _ _ _ ok.valid, entryEq] at first
        obtain ⟨mid, next, step⟩ := sourceRun_ok ok live get current rfl first (by omega)
        obtain ⟨words, path, arity, decoded⟩ := ih next (by simpa using rest) tail (by omega)
        refine ⟨words, ?_, arity, decoded⟩
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at path
        have path' := (beginPath.trans step) words _ path
        exact path'.mono (by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

end Silmaril.Proofs.Machine.BNIL.Simulation
