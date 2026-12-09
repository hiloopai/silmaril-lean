module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Lookup

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash (Seed)
open Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator
open Silmaril.Languages.Starlark.Functions (Program validate)
open Silmaril.Languages.Starlark.Functions.Lowering (coreClosureMeaning denoteExpr denoteExprWith)

private theorem dictEntries_result (state : State) (address : Address) :
    dictEntries address state = match Comparison.dictionaryEntries state.heap address with
      | .ok entries => .ok entries state
      | .error error => .error error state := by
  cases cell : state.heap[address]? with
  | none =>
    simp only [dictEntries, projectCell, getCell, cell, Comparison.dictionaryEntries, bind, EStateM.bind]
  | some stored =>
    rcases stored with ⟨contents, frozen⟩
    cases contents <;> simp only [dictEntries, projectCell, getCell, cell,
      Comparison.dictionaryEntries, bind, EStateM.bind] <;> rfl

private theorem index_lookup (state : State) (address : Address) (key : Value) :
    readIndex (.dict address) key state =
      fromExcept ((Comparison.lookupDictionary state.heap address key).bind (Operation.index.finish key)) state := by
  simp only [readIndex, readDict, bind, EStateM.bind]
  rw [dictEntries_result]
  unfold Comparison.lookupDictionary
  cases Comparison.dictionaryEntries state.heap address with
  | error => rfl
  | ok rows =>
    change ((match state.keyOf key with
      | .error error => .error error state
      | .ok code => match findEntry code rows with
        | some entry => .ok entry.value state
        | none => .error (.missingKey key) state) : Outcome Value) = _
    have byHeap : ({ heap := state.heap } : State).keyOf key = state.keyOf key := by cases key <;> rfl
    simp only [bind, Except.bind, byHeap]
    cases state.keyOf key with
    | error => rfl
    | ok code =>
      cases selected : findEntry code rows <;> simp only [pure, Except.pure, selected] <;> rfl

private theorem canonical_lookup (op : Operation) (state : State) (address : Address) (key : Value) :
    op.canonical (.dict address) key state =
      fromExcept ((Comparison.lookupDictionary state.heap address key).bind (op.finish key)) state := by
  cases op with
  | index => exact index_lookup state address key
  | member | notMember =>
    simp only [Operation.canonical, Comparison.apply, Comparison.evaluate,
      Comparison.containsAt, Comparison.MembershipTarget.ofValue, Comparison.finish]
    cases Comparison.lookupDictionary state.heap address key <;>
      simp [Operation.finish, Except.bind, Except.map, Functor.map, Option.isNone]

theorem apply_state (seed : Seed) (op : Operation) (receiver key : Value) (state : State) :
    (apply seed op receiver key state).state = state := by
  cases receiver <;> try rfl
  simp only [apply]
  split
  · rfl
  · split <;> rfl

theorem apply_refines (seed : Seed) (op : Operation) (receiver key : Value) (state : State)
    (out : Outcome Value) (observed : (apply seed op receiver key state).toCanonical = some out) :
    op.canonical receiver key state = out := by
  cases receiver <;> try (simp [apply, Result.toCanonical] at observed)
  rename_i address
  have agreement := lookup_refines seed state address key
  rw [canonical_lookup]
  cases found : lookup seed state address key with
  | ok picked =>
    rw [found] at agreement
    rw [agreement]
    simp only [Except.bind]
    cases completed : op.finish key picked with
    | error error =>
      change (.error error state : Outcome Value) = out
      simpa [apply, found, completed, Result.toCanonical] using observed
    | ok value =>
      change (.ok value state : Outcome Value) = out
      simpa [apply, found, completed, Result.toCanonical] using observed
  | error failure =>
    cases failure with
    | outside =>
      simp only [found] at observed
      cases observed
    | runtime error =>
      rw [found] at agreement
      rw [agreement]
      change (.error error state : Outcome Value) = out
      simpa [apply, found, Result.toCanonical] using observed

private theorem evalPair_refines (seed : Seed) (op : Operation) (left : Outcome Value)
    (right : Meaning Value) (out : Outcome Value)
    (observed : (evalPair seed op left right).toCanonical = some out) :
    Outcome.resume left (fun a next =>
      Outcome.resume (right next) (match op with
        | .index => op.canonical a
        | .member | .notMember => fun b => op.canonical b a)) = out := by
  cases left with
  | error error reached =>
    exact Option.some.inj observed
  | ok a reached =>
    cases second : right reached with
    | error error next =>
      have failed : evalPair seed op (.ok a reached) right = .error (.runtime error) next := by
        simp only [evalPair, Outcome.resume, second]
      rw [failed] at observed
      simpa only [Outcome.resume, second, Result.toCanonical, Option.some.injEq] using observed
    | ok b next =>
      cases op <;> simp only [evalPair, Outcome.resume, second] at observed ⊢
      · exact apply_refines seed .index a b next out observed
      · exact apply_refines seed .member b a next out observed
      · exact apply_refines seed .notMember b a next out observed

theorem eval_refines (program : Program) (seed : Seed)
    (expression : Languages.Starlark.Functions.Lowering.Expr) (state : State)
    (out : Outcome Value) (observed : (eval program seed expression state).toCanonical = some out) :
    denoteExpr program (List.range program.size) expression state = out := by
  cases expression <;> try (cases observed)
  case index left right =>
    have agrees := evalPair_refines seed .index (denoteExpr program (List.range program.size) left state)
      (denoteExpr program (List.range program.size) right) out observed
    change denoteExprWith program (List.range program.size) (coreClosureMeaning program (List.range program.size))
      (.index left right) state = out
    rw [denoteExprWith]
    exact agrees
  case compare op left right =>
    cases op <;> try (cases observed)
    case mem =>
      have agrees := evalPair_refines seed .member (denoteExpr program (List.range program.size) left state)
        (denoteExpr program (List.range program.size) right) out observed
      change denoteExprWith program (List.range program.size) (coreClosureMeaning program (List.range program.size))
        (.compare .mem left right) state = out
      rw [denoteExprWith]
      exact agrees
    case notMem =>
      have agrees := evalPair_refines seed .notMember (denoteExpr program (List.range program.size) left state)
        (denoteExpr program (List.range program.size) right) out observed
      change denoteExprWith program (List.range program.size) (coreClosureMeaning program (List.range program.size))
        (.compare .notMem left right) state = out
      rw [denoteExprWith]
      exact agrees

theorem runChecked_refines (program : Program) (seed : Seed)
    (expression : Languages.Starlark.Functions.Lowering.Expr) (state : State) (out : Outcome Value)
    (observed : (runChecked program seed expression state).map Result.toCanonical = .ok (some out)) :
    Languages.Starlark.Functions.runChecked program (.returnExpr expression) state =
      .ok (Outcome.resume out fun value reached => .ok (Iteration.Flow.returned value) reached) := by
  cases checked : validate program (.returnExpr expression) with
  | error error =>
    simp [Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.runChecked, checked, Except.bind, bind, Except.map] at observed
  | ok doneValue =>
    have result : (eval program seed expression state).toCanonical = some out := by
      simpa [Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.runChecked, checked, Except.bind, bind, Except.map, pure, Except.pure] using observed
    simp only [Languages.Starlark.Functions.runChecked, checked, bind, Except.bind, pure, Except.pure, Languages.Starlark.Functions.run]
    rw [Languages.Starlark.Functions.denoteBody]
    change Except.ok (Outcome.resume (denoteExpr program (List.range program.size) expression state)
      (fun value reached => .ok (Iteration.Flow.returned value) reached)) = _
    rw [eval_refines program seed expression state out result]

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator
