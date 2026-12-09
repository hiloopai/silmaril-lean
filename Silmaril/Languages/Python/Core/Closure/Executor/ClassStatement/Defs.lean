module

public import Silmaril.Languages.Python.Core.Closure.Executor.ClassInit.Defs

/-! # Checked class-statement construction

The class call runs with the original reached inputs. The caller may
publish the returned value only on success; failures carry the reached heap. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.ClassStatement

open Core.Module.Dictionary (Object)

abbrev Layout₀ : Layout := ⟨0, 0, 0⟩
def frame : Frame Layout₀ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩

structure Plan where
  header : ClassPrepare.Header Layout₀
  body : Class.Prepared.Plan

def Plan.destination (plan : Plan) : String := plan.header.name

inductive Phase where
  | prepare | body | allocate | initialize
  deriving DecidableEq, Repr

inductive Stop where
  | rejected (phase : Phase) (failure : Failure)
  | fault (phase : Phase) (fault : Fault)
  | fuel (phase : Phase)
  deriving DecidableEq, Repr

abbrev Reached (H α : Type) := List Event × EStateM.Result Stop H α

def Reached.project {H K α : Type} (f : H → K) : Reached H α → Reached K α
  | (events, .ok value heap) => (events, .ok value (f heap))
  | (events, .error stop heap) => (events, .error stop (f heap))

def Reached.next {H α β : Type} (prior : Reached H α) (step : H → α → Reached H β) : Reached H β :=
  match prior with
  | (events, .ok value heap) =>
    let (later, result) := step heap value
    (events ++ later, result)
  | (events, .error stop heap) => (events, .error stop heap)

def liftResult {H α : Type} (phase : Phase) : EStateM.Result Failure H α → Reached H α
  | .ok value heap => ([], .ok value heap)
  | .error failure heap => ([], .error (.rejected phase failure) heap)

def liftCheck {H α : Type} (phase : Phase) (heap : H) (result : Except Failure α) : Reached H α :=
  liftResult phase (withHeap heap result)

def bodyAt {H : Type} (ops : Preparation H) (globals : GlobalLookup) (heap : H)
    (object : Object) (body : Class.Prepared.Plan) : EStateM.Result Failure H Value :=
  let live := ops.project heap
  match live.namespaceDictionaryEntries? object with
  | none => .error .unsupportedClass heap
  | some before =>
    if !Class.Prepared.validSpace before then .error .unsupportedClass heap else
      match body.run (live.lookupGlobal globals) before with
      | .ok _ after => finishPreparedClassBody ops heap object before after (.ok ())
      | .error failure after => finishPreparedClassBody ops heap object before after (.error failure)

/-- The finite and ordinary machines settle the same hook body. They retain
native fault versus exhaustion versus a defined Python exception. -/
abbrev Invoke (H : Type) := Phase → Nat → H → Body Layout₀ → Reached H Value

def runWith {H : Type} (ops : Preparation H) (invoke : Invoke H) (table : CodeTable) (globals : GlobalLookup)
    (builder : Class.Builder) (plan : Plan) (fuel : Nat) (heap : H) : Reached H Value :=
  (liftResult .prepare (plan.header.prepareWith ops table globals builder frame heap)).next fun heap prepared =>
  (invoke .prepare fuel heap (prepared.body Layout₀)).next fun heap result =>
  (liftCheck .prepare heap (prepared.checkedResult (ops.project heap) (.ok result))).next fun heap object =>
  (liftResult .body (bodyAt ops globals heap object plan.body)).next fun heap _ =>
  let input := ClassNew.Input.ofPrepared prepared object
  (liftResult .allocate (input.prepareWith ops table heap)).next fun heap allocate =>
  (invoke .allocate fuel heap (allocate.body Layout₀)).next fun heap allocated =>
  (liftResult .initialize (ClassInit.prepareWith ops table input allocated heap)).next fun heap init =>
  match init with
  | none => ([], .ok allocated heap)
  | some init =>
    (invoke .initialize fuel heap (init.body Layout₀)).next fun heap returned =>
    liftCheck .initialize heap ((ClassInit.checkReturn (ops.project heap) returned).map fun _ => allocated)

def settleState (phase : Phase) : State → EStateM.Result Stop Heap Value
  | .finished heap (.ok value) => .ok value heap
  | .finished heap (.error error) => .error (.rejected phase (.defined error)) heap
  | .faulted heap _ fault => .error (.fault phase fault) heap
  | .running heap .. | .delivering heap .. | .receiving heap .. => .error (.fuel phase) heap

def invokeOrdinary (table : CodeTable) (globals : GlobalLookup) : Invoke Heap := fun phase fuel heap body =>
  let (events, state) := runPrefixWith table globals .stock fuel (.running heap frame body [])
  (events, settleState phase state)

/-- The bound counts ordinary executor steps per hook, not header reads.
An exhausted phase is not retried and cannot publish a result. -/
def hookFuel : Nat := 1024

def run (table : CodeTable) (globals : GlobalLookup) (builder : Class.Builder)
    (plan : Plan) (fuel : Nat) (heap : Heap) : Reached Heap Value :=
  runWith Preparation.ordinary (invokeOrdinary table globals) table globals builder plan fuel heap

end Silmaril.Languages.Python.Core.Closure.Executor.ClassStatement
