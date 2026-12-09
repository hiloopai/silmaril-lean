module

public import Silmaril.Languages.Starlark.Functions.Continuation.Nested.Defs
import Silmaril.Languages.Starlark.Functions.Continuation.Thms
import Silmaril.Languages.Starlark.Functions.CallDepth.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Continuation.Nested

open Silmaril.Languages.Starlark
open Functions Functions.Continuation Functions.Continuation.Nested
open Lists
open Lists.Iteration (Flow)

private def oracle (program : Program) (available : List Nat) : Lowering.ClosureMeaning available :=
  fun plan => denoteBody program (withoutDeclaration available plan.id) plan.body

private theorem atom_eval (program : Program) (available : List Nat)
    (execute : Lowering.ClosureMeaning available) (expr : Expr) :
    Lowering.denoteExprWith program available execute (.atom expr) = Lists.denote expr := by
  rw [Lowering.denoteExprWith]

set_option backward.isDefEq.respectTransparency false in
private theorem leaf_unindexed (program : Program) (available : List Nat)
    (body : Body) (state : State) (accepted : isLeaf body = true) :
    denoteBody program [] body state = denoteBody program available body state := by
  fun_cases isLeaf body
  all_goals simp_all only [isLeaf, Bool.false_eq_true]
  all_goals simp only [denoteBody, atom_eval]
  congr 1
  funext flow
  cases flow <;> try rfl
  funext next
  simp only [denoteBody, atom_eval]

private def activeCode (id : Nat) := CallDepth.Code.function id
private def frame (id : Nat) := CallDepth.Frame.user (activeCode id) false
private def permits (program : Program) (available : List Nat) (stack : CallDepth.Stack) : Prop :=
  ∀ id < program.size, id ∈ available ↔ ¬ CallDepth.Active stack (activeCode id)

private theorem permits_root (program : Program) : permits program (List.range program.size) rootStack := by
  intro id inRange
  simp [activeCode, CallDepth.Active, rootStack, inRange]

private theorem permits_push (program : Program) (available : List Nat) (stack : CallDepth.Stack)
    (id : Nat) (h : permits program available stack) :
    permits program (withoutDeclaration available id) (stack.push (frame id)) := by
  intro other inRange
  rw [withoutDeclaration, List.mem_filter, h other inRange]
  simp [frame, activeCode, CallDepth.Active, ne_comm]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

private def storeResult (target : Binding) (value : Lists.Value) : Meaning Flow :=
  fun next => .ok .next (next.write target value)

private def invoke (program : Program) (available : List Nat) (target : Binding)
    (fn : Lists.Value) (actual : Actual) (state : State) : Outcome Flow :=
  Outcome.resume (Lowering.denoteDispatchWith program available (oracle program available) fn actual state)
    (storeResult target)

private theorem expand_plain (values : List Lists.Value) (state : State) :
    EvaluatedArguments.expand ⟨values, [], none, none⟩ state = .ok ⟨values, []⟩ state := by
  simp [EvaluatedArguments.expand, expandStar, expandStarStar, bind, EStateM.bind, pure, EStateM.pure]

private theorem assignment (program : Program) (available : List Nat) (request : Request) (state : State) :
    denoteBody program available request.body state =
      Outcome.resume (operands request.callee request.arg state) fun (fn, actual) reached =>
        invoke program available request.target fn actual reached := by
  rcases request with ⟨target, callee, arg⟩
  unfold Request.body
  rw [denoteBody]
  change Outcome.resume (Lowering.denoteExprWith program available (oracle program available)
    (.call (.atom callee) (arg.toList.map Lowering.Expr.atom) [] none none) state) (storeResult target) = _
  rw [Lowering.denoteExprWith]
  rw [List.mapM_subtype (g := Lowering.denoteExprWith program available (oracle program available))
    (fun _ _ => rfl), List.unattach_attach]
  simp only [atom_eval, Lowering.argumentExprs, List.map_nil, List.append_nil, Option.toList_none]
  unfold operands
  cases arg <;>
    simp only [Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.mapM_nil,
      List.mapM_cons, atom_eval, Lowering.argumentShape, bind, EStateM.bind, pure, EStateM.pure]
  case none =>
    cases got : Lists.denote callee state with
    | error fault reached => simp only [Outcome.resume]
    | ok fn reached =>
      simp only [expand_plain, Outcome.resume, invoke]
      simp [Lowering.denoteApplicationWith, ArgumentShape.collect, expand_plain, bind, EStateM.bind]
  case some atom =>
    cases got : Lists.denote callee state with
    | error fault reached => simp only [Outcome.resume]
    | ok fn reached =>
      cases argResult : Lists.denote atom reached with
      | error fault after => simp only [argResult, Outcome.resume]
      | ok value after =>
        simp only [argResult, expand_plain, Outcome.resume, invoke]
        simp [Lowering.denoteApplicationWith, ArgumentShape.collect, expand_plain, bind, EStateM.bind]

private theorem dispatch (program : Program) (available : List Nat) (stack : CallDepth.Stack)
    (target : Binding) (state : State) (fn : Lists.Value) (actual : Actual)
    (allowed : permits program available stack) :
    match suspendAt program stack target state fn actual with
    | .done (.error (fault, reached)) => invoke program available target fn actual state = .error fault reached
    | .done (.ok call) => ∃ id, call.stack = stack.push (frame id) ∧
        invoke program available target fn actual state = deliver ⟨call.caller, call.destination, none⟩
          (denoteBody program (withoutDeclaration available id) call.body call.active)
    | _ => True := by
  cases fn <;> try rfl
  case builtin => trivial
  case function address =>
    unfold suspendAt invoke Lowering.denoteDispatchWith Lowering.denoteDispatchUsing prepareExpanded
    simp only [bind, EStateM.bind]
    cases cell : getClosure address state with
    | error fault reached => rfl
    | ok closure reached =>
      cases link : program[closure.declaration]? with
      | none => simp [link, Outcome.resume, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
      | some declaration =>
        by_cases fresh : CallDepth.Active stack (activeCode closure.declaration)
        · have entry : CallDepth.enter (frame closure.declaration) stack = .error (.reentry (activeCode closure.declaration)) stack :=
            (CallDepth.enters_iff ..).mp (.reentry fresh)
          simp only [link, ← show frame closure.declaration = .user (.function closure.declaration) false from rfl,
            CallDepth.beginCall, entry]
        · have entry : CallDepth.enter (frame closure.declaration) stack = .ok () (stack.push (frame closure.declaration)) :=
            (CallDepth.enters_iff ..).mp (.nonrecursive fresh)
          have member : closure.declaration ∈ available := (allowed closure.declaration
            (Array.getElem?_eq_some_iff.mp link).1).mpr fresh
          simp only [link, ← show frame closure.declaration = .user (.function closure.declaration) false from rfl,
            CallDepth.beginCall, entry, bindFrame, bind, EStateM.bind,
            activationPermit_of_mem _ member, fromExcept, pure, EStateM.pure]
          cases binding : declaration.bind closure.defaults actual with
          | error fault => simp [Outcome.resume, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
          | ok assigned =>
            simp only [EStateM.pure]
            cases packed : packArgs declaration.signature assigned reached with
            | error fault after => simp [Outcome.resume]
            | ok slots after =>
              refine ⟨closure.declaration, rfl, ?_⟩
              simp only [oracle, deliver, afterAssignment]
              cases denoteBody program (withoutDeclaration available closure.declaration) declaration.body
                (activate after declaration closure.captures slots) <;> rfl

private theorem request_body {body : Body} {request : Request} (h : request? body = some request) :
    request.body = body := by
  unfold request? at h
  split at h
  · have same := Option.some.inj h
    subst request
    rfl
  · have same := Option.some.inj h
    subst request
    rfl
  · contradiction

private theorem tail_eq (program : Program) (available : List Nat) (request : Request)
    (tail : Option Expr) (state : State) :
    afterAssignment tail (denoteBody program available request.body state) =
      denoteBody program available (match tail with
        | none => request.body
        | some atom => .seq request.body (.returnExpr (.atom atom))) state := by
  cases tail with
  | none => rfl
  | some atom =>
    rw [denoteBody]
    cases result : denoteBody program available request.body state with
    | error => rfl
    | ok flow reached =>
      have flowNext : flow = .next := by
        rw [Request.body, denoteBody] at result
        change Outcome.resume (Lowering.denoteExprWith program available (oracle program available)
          (.call (.atom request.callee) (request.arg.toList.map Lowering.Expr.atom) [] none none) state)
          (storeResult request.target) = _ at result
        cases got : Lowering.denoteExprWith program available (oracle program available)
          (.call (.atom request.callee) (request.arg.toList.map Lowering.Expr.atom) [] none none) state <;>
          simp [got, Outcome.resume, storeResult] at result
        exact result.1.symm
      cases flowNext
      change afterAssignment (some atom) (.ok .next reached) = denoteBody program available (.returnExpr (.atom atom)) reached
      rw [denoteBody]
      change _ = Outcome.resume (Lowering.denoteExprWith program available (oracle program available) (.atom atom) reached) _
      rw [atom_eval]
      rfl

private theorem deliver_tail (pending : Pending) (out : Outcome Flow) :
    deliver pending out = afterAssignment pending.tail (deliver {pending with tail := none} out) := rfl

private theorem unwind_stopped (pending : List Pending) (stack : CallDepth.Stack)
    (reason : Stop) (state : State) (out : Outcome Flow) :
    unwind pending stack (.stopped reason state) ≠ .done out := by
  induction pending generalizing stack reason state with
  | nil => simp [unwind]
  | cons _ _ ih =>
    unfold unwind
    split
    · simp
    · apply ih

set_option backward.isDefEq.respectTransparency false in
private theorem drive_sound (program : Program) (budget : Nat) (available : List Nat)
    (pending : List Pending) (stack : CallDepth.Stack) (request : Request) (tail : Option Expr)
    (state : State) (out : Outcome Flow) (allowed : permits program available stack)
    (ran : drive program budget pending stack request tail state = .done out) :
    unwind pending stack (.done (afterAssignment tail (denoteBody program available request.body state))) = .done out := by
  induction budget generalizing available pending stack request tail state with
  | zero =>
    simp only [drive] at ran
    exact False.elim (unwind_stopped _ _ _ _ _ ran)
  | succ remaining ih =>
    simp only [drive] at ran
    rw [assignment]
    cases args : operands request.callee request.arg state with
    | error fault reached =>
      simpa only [args, Outcome.resume, show afterAssignment tail (.error fault reached) = .error fault reached by cases tail <;> rfl] using ran
    | ok pair reached =>
      obtain ⟨fn, actual⟩ := pair
      simp only [args] at ran
      dsimp only [Outcome.resume]
      have step := dispatch program available stack request.target reached fn actual allowed
      cases entered : suspendAt program stack request.target reached fn actual with
      | unsupported | entryFault =>
        simp only [entered] at ran
        exact False.elim (unwind_stopped _ _ _ _ _ ran)
      | done enter =>
        cases enter with
        | error pair =>
          obtain ⟨fault, after⟩ := pair
          simp only [entered] at step ran
          rw [step]
          cases tail <;> exact ran
        | ok call =>
          simp only [entered] at step ran
          obtain ⟨id, pushed, finished⟩ := step
          rw [finished, ← deliver_tail ⟨call.caller, call.destination, tail⟩]
          split at ran
          next leaf =>
            rw [leaf_unindexed _ (withoutDeclaration available id) _ _ leaf, pushed] at ran
            simpa only [unwind, CallDepth.leave_push] using ran
          next notLeaf =>
            split at ran
            next first atom body =>
              split at ran
              next inner parsed =>
                have sub := ih (withoutDeclaration available id) (⟨call.caller, call.destination, tail⟩ :: pending)
                  call.stack inner (some atom) call.active (pushed ▸ permits_push program available stack id allowed) ran
                rw [tail_eq, request_body parsed] at sub
                dsimp only at sub
                rw [← body, pushed] at sub
                simpa only [unwind, CallDepth.leave_push] using sub
              next => exact False.elim (unwind_stopped _ _ _ _ _ ran)
            next => exact False.elim (unwind_stopped _ _ _ _ _ ran)

theorem runBody_sound (program : Program) (budget : Nat) (body : Body) (state : State) (out : Outcome Flow)
    (ran : Nested.runBody program budget body state = .done out) : Functions.run program body state = out := by
  unfold Nested.runBody at ran
  cases parsed : request? body with
  | some request =>
    simp only [parsed] at ran
    have agree := drive_sound program budget (List.range program.size) [] rootStack request none state out
      (permits_root program) ran
    rw [request_body parsed] at agree
    exact Result.done.inj agree
  | none =>
    simp only [parsed] at ran
    split at ran
    · next target atom =>
        exact Functions.Continuation.runBody_sound program (.assignExpr target (.atom atom)) state out
          (Result.done.inj ran ▸ rfl)
    · next target id =>
        cases legacy : Continuation.runBody program (.define target id) state with
        | unsupported | entryFault => simp [legacy] at ran
        | done reached =>
          simp only [legacy, Result.done.injEq] at ran
          exact ran ▸ Functions.Continuation.runBody_sound _ _ _ _ legacy
    · contradiction

end Silmaril.Proofs.Languages.Starlark.Functions.Continuation.Nested
