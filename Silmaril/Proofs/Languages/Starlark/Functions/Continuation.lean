module

public import Silmaril.Languages.Starlark.Functions.Continuation.Defs
public import Silmaril.Languages.Starlark.Functions.CallDepth.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Continuation

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Continuation
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (Flow)
open Lowering (callValue)

private theorem atom_eval (program : Program) (available : List DeclarationId)
    (execute : Lowering.ClosureMeaning available) (expr : Expr) :
    Lowering.denoteExprWith program available execute (.atom expr) = Lists.denote expr := by
  rw [Lowering.denoteExprWith]

set_option backward.isDefEq.respectTransparency false in
private theorem leaf_unindexed (program : Program) (available : List DeclarationId)
    (body : Body) (state : State) (accepted : isLeaf body = true) :
    denoteBody program [] body state = denoteBody program available body state := by
  fun_cases isLeaf body
  all_goals simp_all only [isLeaf, Bool.false_eq_true]
  all_goals simp only [denoteBody]
  all_goals simp only [atom_eval]
  congr 1
  funext flow
  cases flow <;> try rfl
  funext next
  simp only [denoteBody, atom_eval]

private theorem entry_root (id : Nat) :
    CallDepth.enter (.user (.function id) false) rootStack =
      .ok () (rootStack.push (.user (.function id) false)) := by
  apply (CallDepth.enters_iff ..).mp
  apply CallDepth.Enters.nonrecursive
  simp [CallDepth.Active, rootStack]

private def finishValue (target : Binding) (value : Lists.Value) : Meaning Flow :=
  fun state => .ok .next (state.write target value)

private def available (program : Program) : List Nat := List.range program.size
private def oracleBody (program : Program) : Lowering.ClosureMeaning (available program) :=
  fun plan => denoteBody program (withoutDeclaration (available program) plan.id) plan.body

private theorem deliver_eq (program : Program) (body : Body) (active caller : State)
    (target : Binding) (id : Nat) (out : Outcome Flow)
    (h : runSuspended program ⟨target, caller, rootStack.push (.user (.function id) false), body, active⟩ = .done out) :
    (match denoteBody program (withoutDeclaration (available program) id) body active with
      | .ok flow state => finishValue target (callValue flow) (restoreCaller caller state)
      | .error error state => .error error (restoreCaller caller state)) = out := by
  unfold runSuspended at h
  split at h
  next leaf =>
    rw [leaf_unindexed _ (withoutDeclaration (available program) id) _ _ leaf] at h
    simp only [resume, CallDepth.leave_push, beq_self_eq_true, ite_true, Progress.done.injEq] at h
    cases bodyResult : denoteBody program (withoutDeclaration (available program) id) body active <;>
      simpa only [bodyResult, finishValue] using h
  next => contradiction

private theorem dispatch_eq (program : Program) (target : Binding) (callee : Lists.Value) (actual : Actual)
    (state : State) (out : Outcome Flow) (ran : dispatch program target callee actual state = .done out) :
    Outcome.resume (Lowering.denoteDispatchWith program (available program) (oracleBody program) callee actual state)
      (finishValue target) = out := by
  cases callee <;> try {
    simp only [dispatch, suspend, suspendAt, Progress.done.injEq] at ran
    first | contradiction | exact ran }
  case function address =>
    simp only [dispatch, suspend, suspendAt] at ran
    simp only [Lowering.denoteDispatchWith, Lowering.denoteDispatchUsing, prepareExpanded, bind, EStateM.bind]
    cases cell : getClosure address state with
    | error fault reached => simpa only [cell, Progress.done.injEq, Outcome.resume] using ran
    | ok closure reached =>
      rw [cell] at ran
      cases link : program[closure.declaration]? with
      | none => simpa [link, Outcome.resume, throw, throwThe, MonadExceptOf.throw, EStateM.throw] using ran
      | some declaration =>
        have bound : closure.declaration < program.size := (Array.getElem?_eq_some_iff.mp link).1
        have member : closure.declaration ∈ available program := List.mem_range.mpr bound
        simp only [link, CallDepth.beginCall, entry_root, bindFrame, bind, EStateM.bind] at ran
        simp only [link, activationPermit_of_mem _ member, fromExcept, pure, EStateM.pure, EStateM.bind]
        cases binding : declaration.bind closure.defaults actual with
        | error fault => simpa [binding, fromExcept, Outcome.resume, throw, throwThe, MonadExceptOf.throw, EStateM.throw] using ran
        | ok assigned =>
          simp only [binding, fromExcept, pure, EStateM.pure] at ran
          simp only [EStateM.pure]
          cases packed : packArgs declaration.signature assigned reached with
          | error fault after => simpa [packed, Outcome.resume] using ran
          | ok slots after =>
            simp only [packed] at ran
            have delivered := deliver_eq program declaration.body (activate after declaration closure.captures slots)
              state target closure.declaration out ran
            simp only [oracleBody]
            cases bodyResult : denoteBody program (withoutDeclaration (available program) closure.declaration) declaration.body
              (activate after declaration closure.captures slots) <;>
              simpa only [Outcome.resume, bodyResult] using delivered

private theorem expand_plain (values : List Lists.Value) (state : State) :
    EvaluatedArguments.expand ⟨values, [], none, none⟩ state = .ok ⟨values, []⟩ state := by
  simp [EvaluatedArguments.expand, expandStar, expandStarStar, bind, EStateM.bind, pure, EStateM.pure]

private theorem call_eq (program : Program) (target : Binding) (callee : Expr) (arg : Option Expr)
    (state : State) (out : Outcome Flow) (ran : assignCall program target callee arg state = .done out) :
    denoteBody program (available program)
      (.assignExpr target (.call (.atom callee) (arg.toList.map Lowering.Expr.atom) [] none none)) state = out := by
  rw [denoteBody]
  change Outcome.resume (Lowering.denoteExprWith program (available program) (oracleBody program)
    (.call (.atom callee) (arg.toList.map Lowering.Expr.atom) [] none none) state) (finishValue target) = out
  rw [Lowering.denoteExprWith]
  rw [List.mapM_subtype (g := Lowering.denoteExprWith program (available program) (oracleBody program))
    (fun _ _ => rfl), List.unattach_attach]
  simp only [atom_eval, Lowering.argumentExprs, List.map_nil, List.append_nil, Option.toList_none]
  unfold assignCall operands at ran
  cases arg <;>
    simp only [Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.mapM_nil,
      List.mapM_cons, atom_eval, Lowering.argumentShape, bind, EStateM.bind, pure, EStateM.pure] at ran ⊢
  case none =>
    cases got : Lists.denote callee state with
    | error fault reached => simpa only [got, Outcome.resume, Progress.done.injEq] using ran
    | ok fn reached =>
      simp only [got, expand_plain] at ran
      exact dispatch_eq program target fn ⟨[], []⟩ reached out ran
  case some operand =>
    cases got : Lists.denote callee state with
    | error fault reached => simpa only [got, Outcome.resume, Progress.done.injEq] using ran
    | ok fn reached =>
      rw [got] at ran
      cases argResult : Lists.denote operand reached with
      | error fault after => simpa only [argResult, Outcome.resume, Progress.done.injEq] using ran
      | ok value after =>
        simp only [argResult, expand_plain] at ran
        simp only [argResult]
        change Outcome.resume (Lowering.denoteApplicationWith program (available program) (oracleBody program)
          ⟨1, [], false, false⟩ [fn, value] after) (finishValue target) = out
        rw [show Lowering.denoteApplicationWith program (available program) (oracleBody program)
            ⟨1, [], false, false⟩ [fn, value] after =
            Lowering.denoteDispatchWith program (available program) (oracleBody program) fn ⟨[value], []⟩ after by
          simp [Lowering.denoteApplicationWith, ArgumentShape.collect, expand_plain, bind, EStateM.bind]]
        exact dispatch_eq program target fn ⟨[value], []⟩ after out ran

theorem runBody_sound (program : Program) (body : Body) (state : State) (out : Outcome Flow)
    (ran : runBody program body state = .done out) : Functions.run program body state = out := by
  change denoteBody program (available program) body state = out
  unfold runBody at ran
  split at ran
  next target callee => exact call_eq program target callee none state out ran
  next target callee arg => exact call_eq program target callee (some arg) state out ran
  next => exact Progress.done.inj ran
  next =>
    split at ran
    · exact Progress.done.inj ran
    · contradiction
  next => contradiction

end Silmaril.Proofs.Languages.Starlark.Functions.Continuation
