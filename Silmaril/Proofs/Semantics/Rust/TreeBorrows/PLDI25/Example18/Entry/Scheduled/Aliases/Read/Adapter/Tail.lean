module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open PhaseScheduler (runtimePool)
open Concurrent (PoolSteps PoolSafe)

private theorem result_tail (argG r : Source.Result) : Tail argG r.toExpr := by
  cases r <;> trivial

theorem body_tail {allowed : Sparse.Place → Prop} {scalarRel : OpenCall.ScalarRel}
    {resultRel : OpenCall.ResultRel} {eT eS : Source.Expr} (argGT argGS : Source.Result)
    (body : Callee.Body allowed scalarRel resultRel eT eS) : Tail argGT eT ∧ Tail argGS eS := by
  induction body with
  | ret => exact ⟨result_tail _ _, result_tail _ _⟩
  | store _ _ _ ih => exact ⟨⟨rfl, ⟨trivial, trivial⟩, ih.1⟩, ⟨rfl, ⟨trivial, trivial⟩, ih.2⟩⟩
  | targetLet _ ih => exact ⟨⟨rfl, result_tail _ _, ih.1⟩, ih.2⟩
  | sourceLet _ ih => exact ⟨ih.1, ⟨rfl, result_tail _ _, ih.2⟩⟩

theorem afterF_tail (cell : Sparse.Place) (call : CallId) (arg : Source.Result) (side : Bool) :
    Tail arg (OpenCall.afterF cell call arg side) := by
  cases side with
  | false =>
    exact ⟨rfl, ⟨trivial, trivial⟩, rfl, ⟨rfl, rfl⟩,
      rfl, ⟨trivial, trivial⟩, rfl, trivial, rfl, trivial, trivial⟩
  | true =>
    exact ⟨rfl, ⟨trivial, trivial⟩, rfl, ⟨rfl, rfl⟩, rfl, trivial, rfl, trivial, trivial⟩

private theorem result_roundtrip (r : Source.Result) : r.toExpr.toResult = some r := by
  cases r <;> rfl

private theorem fill_tail {argG : Option Source.Result} {a b : Source.Expr} (k : List Source.Frame)
    (running : a.toResult = none) (input : Continuation argG (Source.fill k a)) :
    Continuation argG a ∧ (Continuation argG b → Continuation argG (Source.fill k b)) := by
  induction k generalizing a b with
  | nil => exact ⟨input, id⟩
  | cons frame rest ih =>
    have frameRunning : (frame.fill a).toResult = none := by cases frame <;> rfl
    obtain ⟨input, restore⟩ := ih (b := frame.fill b) frameRunning input
    change Continuation argG a ∧ (Continuation argG b → Continuation argG (Source.fill rest (frame.fill b)))
    apply And.imp_right (fun within => restore ∘ within)
    cases frame <;> simp only [Source.Frame.fill, Continuation] at input ⊢
    case callL => rw [input.1] at running; cases running
    case callR =>
      cases argG with
      | none => cases input.2
      | some arg =>
        have exactArg : a = arg.toExpr := (Option.some.inj input.2).symm
        rw [exactArg, result_roundtrip] at running
        cases running
    case writeL => exact ⟨input.1, fun h => ⟨h, input.2⟩⟩
    case writeR => exact ⟨input.2, fun h => ⟨input.1, h⟩⟩
    case letRhs => exact ⟨input.2.1, fun h => ⟨input.1, h, input.2.2⟩⟩
    all_goals exact ⟨input, id⟩

private theorem bind_tail {argG : Option Source.Result} {binder : Option String}
    {rhs rest : Source.Expr} {r : Source.Result} (input : Continuation argG (.letE binder rhs rest)) :
    Continuation argG (rest.bindResult binder r) := by
  obtain ⟨rfl, _, tail⟩ := input
  exact tail

private theorem copy_bind_tail {argG : Option Source.Result} {a b : Source.Expr} {s next : Sparse.State}
    (rule : Source.CopyBindHead a s b next []) (input : Continuation argG a) : Continuation argG b := by
  cases rule with
  | bind => exact bind_tail input
  | copyPositive | copyZero => trivial

private abbrev TailHead (program : OpenCall.Program) : Source.HeadRelation :=
  fun e s out s' spawned =>
    OpenCall.Head program e s out s' spawned ∨ SuffixHead e s out s' spawned ∨ LoadHead e s out s' spawned

private theorem head_tail {program other : OpenCall.Program} {argG : Option Source.Result}
    (agree : ∀ arg, argG = some arg → program "g" = other "g")
    (body : ∀ arg fn, argG = some arg → program "g" = some fn → Continuation argG (fn.apply arg))
    {a b : Source.Expr} {s next : Sparse.State}
    (rule : Head program a s b next []) (input : Continuation argG a) :
    TailHead other a s b next [] ∧ Continuation argG b := by
  rcases rule with rule | (rule | rule) | rule
  · cases rule with
    | alloc => exact input.elim
    | entry entry =>
      cases entry with
      | initCallIS | retagIS => exact input.elim
      | copyBind copy => exact ⟨Or.inr (Or.inr (.copyBind copy)), copy_bind_tail copy input⟩
      | openCall rule =>
        cases rule with
        | pure pureRule =>
          cases pureRule with
          | @callPS name arg fn lookup =>
            have nameEq : name = "g" := by
              simpa only [OpenCall.callExpr, Continuation, Expr.val.injEq, List.cons.injEq,
                Sparse.Scalar.function.injEq, and_true] using input.1
            subst name
            cases permitted : argG with
            | none => rw [permitted] at input; cases input.2
            | some allowed =>
              have exactArg : allowed.toExpr = arg.toExpr := by
                simpa only [permitted, Option.map_some, Option.some.injEq] using input.2
              have eq : allowed = arg := by
                simpa only [result_roundtrip, Option.some.injEq] using congrArg Expr.toResult exactArg
              subst allowed
              exact ⟨Or.inl (.pure (.callPS ((agree arg permitted) ▸ lookup))), permitted ▸ body arg fn permitted lookup⟩
          | letPS result => exact ⟨Or.inl (.pure (.letPS result)), bind_tail input⟩
          | refPS => exact input.elim
          | casePS => exact input.elim
        | write size heap tree access => exact ⟨Or.inl (.write size heap tree access), trivial⟩
  · refine ⟨Or.inr (Or.inl (Or.inl rule)), ?_⟩
    cases rule with
    | letPS => exact bind_tail input
    | headImpure exp _ => cases exp <;> trivial
  · refine ⟨Or.inr (Or.inl (Or.inr rule)), ?_⟩
    cases rule with
    | letPS => exact bind_tail input
    | headImpure exp _ => cases exp; trivial
  · refine ⟨Or.inr (Or.inr rule), ?_⟩
    cases rule with
    | copyBind copy => exact copy_bind_tail copy input
    | derefPS => trivial

private theorem continuation_step {program other : OpenCall.Program} {argG : Option Source.Result}
    (agree : ∀ arg, argG = some arg → program "g" = other "g")
    (body : ∀ arg fn, argG = some arg → program "g" = some fn → Continuation argG (fn.apply arg))
    {e : Source.Expr} {s next : Sparse.State} {thread : Thread}
    (input : Continuation argG e) (step : Step program s e thread next) :
    Activation.Step other s e thread next ∧ ∀ e', thread = .inl e' → Continuation argG e' := by
  obtain ⟨out, ⟨k, redex, reduct, rfl, rfl, rule⟩, rfl⟩ := step
  have running : redex.toResult = none :=
    Source.prim_step_result_stuck (bounds program) ⟨[], _, _, rfl, rfl, rule⟩
  obtain ⟨redexOk, restore⟩ := fill_tail (b := reduct) k running input
  obtain ⟨rule, after⟩ := head_tail agree body rule redexOk
  constructor
  · rcases rule with rule | rule | rule
    · exact Or.inl ⟨_, ⟨k, _, _, rfl, rfl, rule⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨_, ⟨k, _, _, rfl, rfl, rule⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, ⟨k, _, _, rfl, rfl, rule⟩, rfl⟩)
  · intro e' eq
    cases h : (Source.fill k reduct).toResult with
    | none =>
      have shape : Source.fill k reduct = e' := by simpa [asThread, h] using eq
      exact shape ▸ restore after
    | some result => simp [asThread, h] at eq

private def PoolTail (argG : Option Source.Result) (pool : Pool) : Prop :=
  ∀ {i : Nat} {e : Source.Expr}, pool.threads[i]? = some (.inl e) → Continuation argG e

private theorem singleton_tail {argG : Option Source.Result} {e : Source.Expr} {s : Sparse.State}
    (input : Continuation argG e) : PoolTail argG (runtimePool (.inl e, s)) := by
  intro i expr lookup
  cases i with
  | zero => cases lookup; exact input
  | succ i => simp [runtimePool] at lookup

private theorem transport {argG : Option Source.Result} {before after : OpenCall.LeafStep}
    (one : ∀ {s e next state}, Continuation argG e → before s e next state →
      after s e next state ∧ ∀ e', next = .inl e' → Continuation argG e')
    {first last : Pool} {schedule : List Nat} (input : PoolTail argG first)
    (run : PoolSteps before first schedule last) :
    PoolSteps after first schedule last ∧ PoolTail argG last := by
  induction run with
  | refl => exact ⟨.refl, input⟩
  | @cons pool _ _ index _ chosen _ ih =>
    cases chosen with
    | @run expr next state lookup step =>
      obtain ⟨matched, preserves⟩ := one (input lookup) step
      have after : PoolTail argG (pool.replace index next state) := by
        intro i expr atSlot
        simp only [Concurrent.Pool.replace] at atSlot
        by_cases same : i = index
        · subst i
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp lookup).1] at atSlot
          exact preserves expr (Option.some.inj atSlot)
        · rw [List.getElem?_set_ne (Ne.symm same)] at atSlot
          exact input atSlot
      obtain ⟨suffix, out⟩ := ih after
      exact ⟨.cons (.run lookup matched) suffix, out⟩

private theorem continuation_runs_iff {program other : OpenCall.Program} {argG : Option Source.Result}
    (agree : ∀ arg, argG = some arg → program "g" = other "g")
    (body : ∀ arg fn, argG = some arg → program "g" = some fn → Continuation argG (fn.apply arg))
    {e : Source.Expr} {s : Sparse.State} (input : Continuation argG e)
    {last : Pool} {schedule : List Nat} :
    PoolSteps (Step program) (runtimePool (.inl e, s)) schedule last ↔
      PoolSteps (Activation.Step other) (runtimePool (.inl e, s)) schedule last := by
  have reverseBody arg fn (eq : argG = some arg) (lookup : other "g" = some fn) :=
    body arg fn eq ((agree arg eq).symm ▸ lookup)
  exact ⟨fun run => (transport (continuation_step agree body) (singleton_tail input) run).1,
    fun run => (transport (fun ok step =>
      let ⟨matched, closed⟩ := continuation_step (fun arg eq => (agree arg eq).symm)
        reverseBody ok (of_activation step)
      ⟨of_activation matched, closed⟩) (singleton_tail input) run).1⟩

private theorem continuation_safe_iff {program other : OpenCall.Program} {argG : Option Source.Result}
    (agree : ∀ arg, argG = some arg → program "g" = other "g")
    (body : ∀ arg fn, argG = some arg → program "g" = some fn → Continuation argG (fn.apply arg))
    {e : Source.Expr} {s : Sparse.State} (input : Continuation argG e) :
    PoolSafe (Step program) (runtimePool (.inl e, s)) ↔
      PoolSafe (Activation.Step other) (runtimePool (.inl e, s)) := by
  have reverseBody arg fn (eq : argG = some arg) (lookup : other "g" = some fn) :=
    body arg fn eq ((agree arg eq).symm ▸ lookup)
  constructor <;> intro safe schedule last run i expr lookup
  · have installed := (continuation_runs_iff agree body input).mpr run
    have closed : PoolTail argG last :=
      (transport (continuation_step agree body) (singleton_tail input) installed).2
    obtain ⟨next, state, step⟩ := safe installed lookup
    exact ⟨next, state, (continuation_step agree body (closed lookup) step).1⟩
  · obtain ⟨matched, closed⟩ := transport (continuation_step agree body) (singleton_tail input) run
    obtain ⟨next, state, step⟩ := safe matched lookup
    exact ⟨next, state, of_activation (continuation_step (fun arg eq => (agree arg eq).symm)
      reverseBody (closed lookup) (of_activation step)).1⟩

private theorem install_agrees (program : OpenCall.Program) (p : Sparse.Place) :
    installReadF program p "g" = program "g" := by simp [installReadF]

theorem tail_runs_iff {program : OpenCall.Program} {p : Sparse.Place} {argG : Source.Result}
    (body : ∀ fn, program "g" = some fn → Tail argG (fn.apply argG))
    {e : Source.Expr} {s : Sparse.State} (input : Tail argG e)
    {last : Pool} {schedule : List Nat} :
    PoolSteps (Step (installReadF program p)) (runtimePool (.inl e, s)) schedule last ↔
      PoolSteps (Activation.Step program) (runtimePool (.inl e, s)) schedule last :=
  continuation_runs_iff (argG := some argG) (fun _ _ => install_agrees program p)
    (fun _ fn eq lookup => by cases eq; exact body fn ((install_agrees program p).symm ▸ lookup)) input

theorem tail_safe_iff {program : OpenCall.Program} {p : Sparse.Place} {argG : Source.Result}
    (body : ∀ fn, program "g" = some fn → Tail argG (fn.apply argG))
    {e : Source.Expr} {s : Sparse.State} (input : Tail argG e) :
    PoolSafe (Step (installReadF program p)) (runtimePool (.inl e, s)) ↔
      PoolSafe (Activation.Step program) (runtimePool (.inl e, s)) :=
  continuation_safe_iff (argG := some argG) (fun _ _ => install_agrees program p)
    (fun _ fn eq lookup => by cases eq; exact body fn ((install_agrees program p).symm ▸ lookup)) input

theorem afterG_local (cell : Sparse.Place) (call : CallId) (side : Bool) :
    Continuation none (OpenCall.afterG cell call side) := by
  cases side with
  | false => exact ⟨rfl, ⟨trivial, trivial⟩, rfl, trivial, rfl, trivial, trivial⟩
  | true => exact ⟨rfl, trivial, rfl, trivial, trivial⟩

theorem continuation_covered {program : OpenCall.Program} {argG : Option Source.Result}
    {e : Source.Expr} {s s' : Sparse.State} {next : Thread}
    (input : Continuation argG e) (step : Step program s e next s') :
    Activation.Step program s e next s' := by
  rcases step_coverage step with active | ⟨⟨frames, redex, rfl, event⟩, _⟩
  · exact active
  · have running : redex.toResult = none := by cases event <;> rfl
    have admitted := (fill_tail (b := redex) frames running input).1
    cases event <;> exact admitted.elim

theorem local_runs_iff {program other : OpenCall.Program}
    {e : Source.Expr} {s : Sparse.State} (input : Continuation none e)
    {last : Pool} {schedule : List Nat} :
    PoolSteps (Step program) (runtimePool (.inl e, s)) schedule last ↔
      PoolSteps (Activation.Step other) (runtimePool (.inl e, s)) schedule last :=
  continuation_runs_iff (argG := none) (fun _ h => by cases h) (fun _ _ h => by cases h) input

theorem local_safe_iff {program other : OpenCall.Program}
    {e : Source.Expr} {s : Sparse.State} (input : Continuation none e) :
    PoolSafe (Step program) (runtimePool (.inl e, s)) ↔
      PoolSafe (Activation.Step other) (runtimePool (.inl e, s)) :=
  continuation_safe_iff (argG := none) (fun _ h => by cases h) (fun _ _ h => by cases h) input

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read
