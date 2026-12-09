module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools.Fork
open OpenCall (seq)

theorem empty_step_iff {program : OpenCall.Program} {p p' : Pool} {i : Nat} :
    Step program p i [] p' ↔ Concurrent.PoolStep (Entry.Scheduled.Step program) p i p' := by
  constructor
  · rintro ⟨found, frames, redex, reduct, inp, out, head⟩
    cases head with
    | scheduled head =>
      simpa only [replaceAndAppend, List.map_nil, List.append_nil, Concurrent.Pool.replace] using
        (Concurrent.PoolStep.run (step := Entry.Scheduled.Step program) found
          ⟨_, ⟨frames, redex, reduct, inp, out, head⟩, rfl⟩)
  · rintro ⟨found, e', ⟨frames, redex, reduct, inp, out, head⟩, rfl⟩
    simpa only [replaceAndAppend, List.map_nil, List.append_nil, Concurrent.Pool.replace] using
      (Step.run (program := program) found ⟨frames, redex, reduct, inp, out, .scheduled head⟩)

private theorem scheduled_no_spawn {program : OpenCall.Program} {e out : Source.Expr}
    {s s' : Sparse.State} {spawned : List Source.Expr}
    (head : Entry.Scheduled.Head program e s out s' spawned) : spawned = [] := by
  rcases head with entry | (publish | base) | load
  · cases entry with
    | alloc => rfl
    | entry head =>
      cases head with
      | initCallIS | retagIS => rfl
      | copyBind head => cases head <;> rfl
      | openCall head => cases head <;> rfl
  · cases publish with
    | letPS => rfl
    | headImpure rule _ => cases rule <;> rfl
  · cases base with
    | letPS => rfl
    | headImpure rule _ => cases rule <;> rfl
  · cases load with
    | derefPS => rfl
    | copyBind head => cases head <;> rfl

/-- Every nonempty physical spawn label consists of the unique operand of
a fork head. Evaluation contexts leave the label unchanged. -/
theorem spawn_singleton {program : OpenCall.Program} {p p' : Pool} {i : Nat}
    {spawned : List Source.Expr} (step : Step program p i spawned p') (nonempty : spawned ≠ []) :
    ∃ child, spawned = [child] := by
  obtain ⟨_, _, _, _, _, _, head⟩ := step
  cases head with
  | scheduled head => exact (nonempty (scheduled_no_spawn head)).elim
  | fork => exact ⟨_, rfl⟩

private theorem fork_head {program : OpenCall.Program} {child out : Source.Expr}
    {s s' : Sparse.State} {spawned : List Source.Expr}
    (head : Head program (.fork child) s out s' spawned) :
    out = .val [.poison] ∧ s' = s ∧ spawned = [child] := by
  cases head with
  | fork => exact ⟨rfl, rfl, rfl⟩
  | scheduled head =>
    rcases head with entry | (free | exit) | load
    · cases entry with
      | entry head =>
        cases head with
        | copyBind head => cases head
        | openCall head => cases head; rename_i pureRule; cases pureRule
    · cases free with | headImpure rule _ => cases rule
    · cases exit with | headImpure rule _ => cases rule
    · cases load with
      | copyBind head => cases head

private theorem fork_bind_head_stuck {program : OpenCall.Program} {child parent out : Source.Expr}
    {s s' : Sparse.State} {spawned : List Source.Expr} :
    ¬ Head program (seq (.fork child) parent) s out s' spawned := by
  intro head
  cases head with
  | scheduled head =>
    rcases head with entry | (free | exit) | load
    · cases entry with
      | entry head =>
        cases head with
        | copyBind head => cases head; rename_i h; cases h
        | openCall head => cases head; rename_i pureRule; cases pureRule; rename_i h; cases h
    · cases free with
      | letPS h => cases h
      | headImpure rule _ => cases rule
    · cases exit with
      | letPS h => cases h
      | headImpure rule _ => cases rule
    · cases load with
      | copyBind head => cases head; rename_i h; cases h

private theorem fork_primitive {program : OpenCall.Program} {child out : Source.Expr}
    {s s' : Sparse.State} {spawned : List Source.Expr}
    (step : Source.PrimStep (Head program) (.fork child) s out s' spawned) :
    out = .val [.poison] ∧ s' = s ∧ spawned = [child] := by
  obtain ⟨frames, redex, reduct, input, rfl, head⟩ := step
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, last, rfl⟩
  · cases input
    exact fork_head head
  · simp only [List.concat_eq_append, Source.fill, List.foldl_append, List.foldl_cons,
        List.foldl_nil] at input
    cases last <;> simp [Source.Frame.fill] at input

theorem fork_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {child parent : Source.Expr}
    (found : p.threads[i]? = some (.inl (seq (.fork child) parent))) :
    Step program p i [child] (replaceAndAppend p i (.inl (seq (.val [.poison]) parent)) p.state [child]) :=
  .run found ⟨[.letRhs none parent], _, _, rfl, rfl, .fork⟩

theorem fork_selected_inv {program : OpenCall.Program} {p p' : Pool} {i : Nat}
    {child parent : Source.Expr} {spawned : List Source.Expr}
    (found : p.threads[i]? = some (.inl (seq (.fork child) parent)))
    (step : Step program p i spawned p') :
    spawned = [child] ∧
      p' = replaceAndAppend p i (.inl (seq (.val [.poison]) parent)) p.state [child] := by
  obtain ⟨actual, frames, redex, reduct, input, output, head⟩ := step
  cases Option.some.inj (actual.symm.trans found)
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, last, rfl⟩
  · cases input
    exact (fork_bind_head_stuck head).elim
  · simp only [seq, List.concat_eq_append, Source.fill, List.foldl_append, List.foldl_cons,
        List.foldl_nil] at input output
    cases last <;> simp [Source.Frame.fill] at input
    obtain ⟨rfl, inward, rfl⟩ := input
    obtain ⟨out, rfl, rfl⟩ := fork_primitive (program := program) (out := Source.fill inner reduct)
      ⟨inner, redex, reduct, inward, rfl, head⟩
    change _ = seq (Source.fill inner reduct) parent at output
    rw [out] at output
    cases output
    exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork
