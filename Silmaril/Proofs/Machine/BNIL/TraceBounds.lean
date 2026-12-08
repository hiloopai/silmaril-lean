module

public import Silmaril.Proofs.Machine.BNIL.Source

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL

/-- An initial trace is preserved verbatim and at most `budget` events are added. -/
structure TraceGrowth (before after : State) (budget : Nat) : Prop where
  keeps : ∃ suffix, after.trace = before.trace ++ suffix
  bounded : after.trace.size ≤ before.trace.size + budget

theorem TraceGrowth.mono {before after : State} {budget : Nat}
    (h : TraceGrowth before after budget) : before.trace.size ≤ after.trace.size := by
  obtain ⟨suffix, eq⟩ := h.keeps
  rw [eq, Array.size_append]
  omega

theorem TraceGrowth.refl (s : State) (budget : Nat) : TraceGrowth s s budget :=
  ⟨⟨#[], Array.append_empty.symm⟩, Nat.le_add_right _ _⟩

theorem TraceGrowth.trans {a b c : State} {n m k : Nat}
    (h : TraceGrowth a b n) (h' : TraceGrowth b c m) (bound : n + m ≤ k) :
    TraceGrowth a c k := by
  obtain ⟨xs, eq⟩ := h.keeps
  obtain ⟨ys, eq'⟩ := h'.keeps
  refine ⟨⟨xs ++ ys, by rw [eq', eq, Array.append_assoc]⟩, ?_⟩
  have := h.bounded
  have := h'.bounded
  omega

theorem TraceGrowth.single (s : State) (mem : Memory) (event : MemEvent) :
    TraceGrowth s ⟨mem, s.trace.push event⟩ 1 :=
  ⟨⟨#[event], Array.push_eq_append⟩, by simp⟩

def stepState : SourceStep → State
  | .next _ _ s | .done _ s => s

variable {p : Program} {layout : MemoryLayout} {tag : UInt64} {f : Frame}
  {stack : Stack} {state : State} {step : SourceStep}

private theorem ok_bind {α β : Type} {x : Except String α} {k : α → Except String β} {v : β} :
    (x >>= k) = .ok v ↔ ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x <;> simp [bind, Except.bind]

private theorem stepStmt_trace {stmt : Stmt}
    (h : stepStmt p layout tag f stack state stmt = .ok step) :
    TraceGrowth state (stepState step) 1 := by
  cases stmt <;> simp only [stepStmt, ok_bind, pure, Except.pure, Except.ok.injEq] at h
  · obtain ⟨_, _, rfl⟩ := h
    exact .refl _ _
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := h
    exact .single _ _ _
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := h
    exact .single _ _ _
  · obtain ⟨_, _, _, _, rfl⟩ := h
    exact .refl _ _

private theorem stepTerm_trace {term : Term}
    (h : stepTerm p f stack state term = .ok step) :
    TraceGrowth state (stepState step) 1 := by
  cases term <;> simp only [stepTerm, ok_bind, pure, Except.pure, Except.ok.injEq] at h
  · subst step
    exact .refl _ _
  · obtain ⟨_, _, rfl⟩ := h
    exact .refl _ _
  · obtain ⟨_, _, h⟩ := h
    cases stack <;> cases h <;> exact .refl _ _
  · obtain ⟨_, _, _, _, rfl⟩ := h
    exact .refl _ _
  · contradiction

/-- The capacity charge per iteration is independent of block size, phi count,
call depth and the number of bytes in a memory operation. -/
theorem sourceStep_trace
    (h : sourceStep p layout tag f stack state = .ok step) :
    TraceGrowth state (stepState step) 1 := by
  unfold sourceStep at h
  split at h
  · simp only [pure_bind] at h
    split at h
    · obtain ⟨_, _, h⟩ := ok_bind.mp h
      split at h
      · exact stepStmt_trace h
      · exact stepTerm_trace h
    · split at h
      · exact stepStmt_trace h
      · exact stepTerm_trace h
  · contradiction

theorem sourceRun_trace {fuel : Nat} {word : UInt64} {after : State}
    (h : sourceRun p layout tag fuel f stack state = .ok (word, after)) :
    TraceGrowth state after fuel := by
  induction fuel generalizing f stack state with
  | zero => contradiction
  | succ fuel ih =>
    rw [sourceRun] at h
    obtain ⟨s, first, rest⟩ := ok_bind.mp h
    have growth := sourceStep_trace first
    cases s with
    | next f stack state => exact growth.trans (ih rest) (by omega)
    | done w s =>
      cases rest
      exact growth.trans (.refl _ fuel) (by omega)

theorem run_trace {id fuel : Nat} {args : List UInt64} {word : UInt64} {after : State}
    (valid : layout.valid = true)
    (h : run p layout tag id args state fuel = .ok (word, after)) :
    TraceGrowth state after fuel := by
  rw [run_eq _ _ _ _ _ _ _ valid] at h
  obtain ⟨_, _, ran⟩ := ok_bind.mp h
  exact sourceRun_trace ran

/-- A sufficient static bound for all successful invocation lists. Each call
gets its own fuel budget and reuses the preceding invocation's trace. -/
theorem runInvocations_trace {calls : List Invocation} {fuel : Nat} {result : RunResult}
    (valid : layout.valid = true)
    (h : runInvocations p layout calls state fuel = .ok result) :
    TraceGrowth state result.state (calls.length * fuel) := by
  induction calls generalizing state result with
  | nil =>
    rw [runInvocations_nil _ _ _ _ valid] at h
    cases h
    exact .refl _ _
  | cons call calls ih =>
    rw [runInvocations_cons _ _ _ _ _ _ valid] at h
    obtain ⟨⟨word, next⟩, first, rest⟩ := ok_bind.mp h
    obtain ⟨out, tail, done⟩ := ok_bind.mp rest
    cases done
    apply (run_trace valid first).trans (ih tail)
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.le_refl _

end Silmaril.Proofs.Machine.BNIL.Simulation
