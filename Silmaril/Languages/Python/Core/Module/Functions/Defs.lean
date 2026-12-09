module

public import Silmaril.Languages.Python.Core.Closure.Executor.Defs
public import Silmaril.Languages.Python.Core.Closure.FunctionModule.Defs
public import Silmaril.Languages.Python.Core.Module.ListObject.Defs

/-! # Module publication and fixed positional calls -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Module.Functions

open Core.Closure
open Core.Closure.Executor (CodeTable Event GlobalLookup)

abbrev GlobalName := String
abbrev ModuleLookup := GlobalName → Except Failure (Option Closure.Value)

def lookupReachedModule (heap : Heap) (base : ModuleLookup) (name : GlobalName) :
    Except Failure (Option Closure.Value) :=
  match heap.lookupGlobal (fun _ => none) name with
  | some value => .ok (some value)
  | none => base name

/-- The real module keys, checked reads of their values, and the distinct
fallback used only by ordinary name lookup. Even a value that cannot be
projected into the linked executor can have a present module key. -/
structure ModuleNamespace where
  contains : GlobalName → Bool
  read : ModuleLookup
  fallback : Heap → ModuleLookup

def ModuleNamespace.bind (space : ModuleNamespace) (name : GlobalName) (value : Closure.Value) : ModuleNamespace :=
  { space with
    contains := fun query => query == name || space.contains query
    read := fun query => if query = name then .ok (some value) else space.read query }

def ModuleNamespace.erase (space : ModuleNamespace) (name : GlobalName) : ModuleNamespace :=
  { space with
    contains := fun query => query != name && space.contains query
    read := fun query => if query = name then .ok none else space.read query }

def ModuleNamespace.reached (space : ModuleNamespace) (heap : Heap) : ModuleNamespace :=
  { space with
    contains := fun query => (heap.lookupGlobal (fun _ => none) query).isSome || space.contains query
    read := lookupReachedModule heap space.read }

/-- A single initialized namespace for scalar values and functions. The
surrounding module owns its initial lookup and the order of top-level actions. -/
structure Session where
  mkWithLists ::
  globals : GlobalLookup
  heap : Heap
  lists : ListHeap
  classBuilder : Class.Builder := .missing
  /-- If name lookup has a builtin fallback, retain the globals-only layer. -/
  moduleGlobals : Option ModuleNamespace := none

def Session.mk (globals : GlobalLookup) (heap : Heap) : Session :=
  ⟨globals, heap, .empty, .missing, none⟩

def Session.bindGlobal (session : Session) (name : GlobalName) (value : Closure.Value) : Session :=
  let bind (lookup : GlobalLookup) : GlobalLookup := fun query => if query = name then some value else lookup query
  { session with
    globals := bind session.globals
    moduleGlobals := session.moduleGlobals.map fun space => space.bind name value }

def Session.unbindGlobal (session : Session) (name : GlobalName) : Session :=
  let unbind (lookup : GlobalLookup) : GlobalLookup := fun query => if query = name then none else lookup query
  { session with
    globals := unbind session.globals
    moduleGlobals := session.moduleGlobals.map fun space => space.erase name }

def Session.readModuleName (session : Session) : Except Failure (Option Closure.Value) :=
  let read := session.moduleGlobals.elim (fun name => .ok (session.globals name)) (·.read)
  lookupReachedModule session.heap read "__name__"

/-- An exact ordinary read at a checked copy site. Only actual absence in
module globals permits consulting the builtin owner. -/
def Session.readLiveName (session : Session) (name : GlobalName) : Except Failure Closure.Value := do
  let read := session.moduleGlobals.elim (fun key => .ok (session.globals key)) (·.read)
  if let some value ← lookupReachedModule session.heap read name then return value
  if let some space := session.moduleGlobals then
    if let some value ← space.fallback session.heap name then return value
  throw (.defined (.nameError name))

/-- A module-level function uses global names for module bindings. Only
function-nested definitions create closure cells in this profile. -/
structure TopFunction where
  ref : CodeRef
  noCaptures : ref.layout.captures = 0

def TopFunction.closure (function : TopFunction) : Function :=
  Function.ofCaptureList function.ref [] function.noCaptures.symm

def TopFunction.value (function : TopFunction) : Closure.Value :=
  .function function.closure

/-- Resolve the layout before publishing the binding. Body execution starts
only with an invocation. This path projects away unobserved metadata. -/
def Session.publish (session : Session) (table : CodeTable) (name : GlobalName)
    (function : TopFunction) : Except Dispatch.Failure Session :=
  (Dispatch.resolve table function.ref).map fun _ => session.bindGlobal name function.value

inductive Operand where
  | literal (value : Closure.Value)
  | readGlobal (name : GlobalName)
  | intDivMod (op : Core.Closure.IntDivModOp) (numerator divisor : Int)
  | intTrueDiv (numerator divisor : Int)
  | floatDiv (operands : Core.Binary64.FloatOperands)
  | floatDivMod (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands)
  | mixedAdd (integer : Int) (floating : Silmaril.Numeric.Ieee754.F64.Finite)
  | floatAdd (left right : Silmaril.Numeric.Ieee754.F64.Finite)
  | floatSub (operands : Core.Binary64.FloatOperands)
  | floatMul (operands : Core.Binary64.FloatOperands)
  | tuple (items : List GlobalTupleItem)
  | textSlice (receiver : Core.Text) (bounds : Core.SliceBounds)

def Operand.lower {layout : Layout} : Operand → Executor.Operand layout
  | .literal value => .literal value
  | .readGlobal name => .readGlobal name
  | .intDivMod op numerator divisor => .intDivMod op numerator divisor
  | .intTrueDiv numerator divisor => .intTrueDiv numerator divisor
  | .floatDivMod op operands => .floatDivMod op operands
  | .floatDiv operands => .floatDiv operands
  | .mixedAdd integer floating => .mixedAdd integer floating
  | .floatAdd left right => .floatAdd left right
  | .floatSub operands => .floatSub operands
  | .floatMul operands => .floatMul operands
  | .tuple items => .tuple (items.map GlobalTupleItem.lower)
  | .textSlice receiver bounds => .textSlice receiver bounds

inductive Destination where
  | discard
  | bindGlobal (name : GlobalName)
  | assert

/-- A synchronous module invocation uses its module lookup throughout the
executor path, including any nested calls. -/
structure Invocation where
  mkWithLists ::
  globals : GlobalLookup
  destination : Destination
  state : Executor.State
  lists : ListHeap
  classBuilder : Class.Builder := .missing
  moduleGlobals : Option ModuleNamespace := none

def Invocation.mk (globals : GlobalLookup) (destination : Destination) (state : Executor.State) : Invocation :=
  ⟨globals, destination, state, .empty, .missing, none⟩

def Session.invocation (session : Session) (destination : Destination) (state : Executor.State) : Invocation :=
  ⟨session.globals, destination, state, session.lists, session.classBuilder, session.moduleGlobals⟩

/-- Use the executor's existing call, return, and error paths. The internal
caller holds only a result slot, so it does not allocate any cells. -/
def Session.prepareCall (session : Session) (destination : Destination) (callee : Operand)
    (arguments : List Operand) : Invocation :=
  let layout : Layout := ⟨1, 0, 0⟩
  let result : Slot layout := .local ⟨0, by decide⟩
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  ⟨session.globals, destination, .running session.heap frame
    (.call result callee.lower (arguments.map Operand.lower) (.ret (.read result))) [], session.lists,
    session.classBuilder, session.moduleGlobals⟩

def Invocation.runPrefix (invocation : Invocation) (table : CodeTable) (fuel : Nat) : List Event × Invocation :=
  let (log, state) := Executor.runPrefixWith table invocation.globals invocation.classBuilder fuel invocation.state
  (log, { invocation with state })

inductive Completion where
  | returned (value : Closure.Value)
  | raised (error : RuntimeError)
  | assertionError
  | fault (error : Executor.Fault)

structure Observation where
  completion : Completion
  residual : Session

/-- Read back writes from the reached invocation before publishing a
successful result or delivering a failure to the module. -/
def reachedSession (globals : GlobalLookup) (heap : Heap) (lists : ListHeap) (builder : Class.Builder)
    (moduleGlobals : Option ModuleNamespace := none) : Session :=
  ⟨heap.lookupGlobal globals, heap.clearGlobalWrites, lists, builder, moduleGlobals.map (·.reached heap)⟩

def Session.reached (session : Session) (heap : Heap) : Session :=
  reachedSession session.globals heap session.lists session.classBuilder session.moduleGlobals

def Session.hasGlobal (session : Session) (name : GlobalName) : Bool :=
  (session.heap.lookupGlobal (fun _ => none) name).isSome ||
    session.moduleGlobals.elim ((session.globals name).isSome) (fun space => space.contains name)

/-- Delete only a real module binding. A builtin of the same name never
makes deletion succeed, but is visible to subsequent ordinary reads. -/
def Session.deleteGlobal (session : Session) (name : GlobalName) : Except RuntimeError Session :=
  if session.hasGlobal name then
    let live := session.reached session.heap
    let deleted := live.unbindGlobal name
    let fallback := live.moduleGlobals.bind fun space => (space.fallback live.heap name).toOption.getD none
    .ok { deleted with globals := fun query => if query = name then fallback else live.globals query }
  else .error (.nameError name)

def truth (value : Closure.Value) (heap : Heap) : Bool := value.truth heap

/-- A reached global write survives any terminal completion. The call's
destination is published only after terminal success. -/
def Invocation.finish? (invocation : Invocation) : Option Observation :=
  match invocation.state with
  | .finished heap (.ok value) =>
    let session : Session := reachedSession invocation.globals heap invocation.lists invocation.classBuilder invocation.moduleGlobals
    match invocation.destination with
    | .discard => some ⟨.returned value, session⟩
    | .bindGlobal name => some ⟨.returned value, session.bindGlobal name value⟩
    | .assert =>
      if truth value heap then some ⟨.returned value, session⟩ else some ⟨.assertionError, session⟩
  | .finished heap (.error error) => some ⟨.raised error,
      reachedSession invocation.globals heap invocation.lists invocation.classBuilder invocation.moduleGlobals⟩
  | .faulted heap _ error => some ⟨.fault error,
      reachedSession invocation.globals heap invocation.lists invocation.classBuilder invocation.moduleGlobals⟩
  | _ => none

/-- Relational readback from an executor terminal state. The returned value
and residual heap are the ones produced by the executor. -/
inductive Settles (globals : GlobalLookup) (lists : ListHeap) (builder : Class.Builder)
    (moduleGlobals : Option ModuleNamespace) : Destination → Executor.State → Observation → Prop where
  | discarded (heap : Heap) (value : Closure.Value) :
      Settles globals lists builder moduleGlobals .discard (.finished heap (.ok value))
        ⟨.returned value, reachedSession globals heap lists builder moduleGlobals⟩
  | assigned (heap : Heap) (name : GlobalName) (value : Closure.Value) :
      Settles globals lists builder moduleGlobals (.bindGlobal name) (.finished heap (.ok value))
        ⟨.returned value, (reachedSession globals heap lists builder moduleGlobals).bindGlobal name value⟩
  | assertTrue (heap : Heap) (value : Closure.Value) (holds : truth value heap = true) :
      Settles globals lists builder moduleGlobals .assert (.finished heap (.ok value))
        ⟨.returned value, reachedSession globals heap lists builder moduleGlobals⟩
  | assertFalse (heap : Heap) (value : Closure.Value) (fails : truth value heap = false) :
      Settles globals lists builder moduleGlobals .assert (.finished heap (.ok value))
        ⟨.assertionError, reachedSession globals heap lists builder moduleGlobals⟩
  | raised (destination : Destination) (heap : Heap) (error : RuntimeError) :
      Settles globals lists builder moduleGlobals destination (.finished heap (.error error))
        ⟨.raised error, reachedSession globals heap lists builder moduleGlobals⟩
  | fault (destination : Destination) (heap : Heap) (stack : Executor.Stack) (error : Executor.Fault) :
      Settles globals lists builder moduleGlobals destination (.faulted heap stack error)
        ⟨.fault error, reachedSession globals heap lists builder moduleGlobals⟩

end Silmaril.Languages.Python.Core.Module.Functions
