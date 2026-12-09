module

public import Silmaril.Languages.Starlark.Functions.Builtins.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Syntax.Defs

public import Silmaril.Languages.Starlark.Functions.FieldAssignment.Site.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions

open Lists
open Lists.Iteration (Flow Suite LoopTarget denoteSuite truth)

abbrev DeclarationId := Nat

def withoutDeclaration (available : List DeclarationId) (id : DeclarationId) : List DeclarationId :=
  available.filter (· != id)

/-- Resolved body code with direct expression operands. -/
inductive Body where
  | total (code : Suite 0)
  | returnExpr (value : Lowering.Expr)
  | assignExpr (target : Binding) (value : Lowering.Expr)
  | assignTargetExpr (target : LoopTarget) (value : Lowering.Expr)
  /-- Install fresh lexical locals, restore the frame on either exit, and commit
  the scoped body’s return value on success. The heap and guard effects survive. -/
  | assignScoped (target : Binding) (locals : List Binding) (body : Body)
  /-- Evaluate scoped RHS code, restore the caller's frame, then bind its
  returned value. Target writes are outside the RHS scope. -/
  | assignTargetScoped (target : LoopTarget) (rhs : Body)
  | setIndexExpr (receiver subscript rhs : Lowering.Expr)
  | setFieldExpr (site : Modules.Resolve.FieldAssignmentSite) (receiver rhs : Lowering.Expr)
  | augmentIndexExpr (op : AugmentedOp) (receiver subscript rhs : Lowering.Expr)
  /-- Finish a staged indexed operation without reading the destination slot again. -/
  | augmentSavedIndex (op : AugmentedOp) (receiver subscript previous rhs : Binding)
  /-- A false `named` flag uses only the ordinary non-set augmentation paths. -/
  | augmentNameExpr (op : AugmentedOp) (target : Binding) (rhs : Lowering.Expr) (named : Bool := true)
  /-- Add two saved values using the integer augmented-assignment profile. -/
  | assignIntegerAdd (target left right : Binding)
  | evalExpr (value : Lowering.Expr)
  /-- Execute scoped code for effects. Discard its result and restore the
  caller's bindings and slots on either exit. -/
  | evalScoped (body : Body)
  /-- Shadow selected bindings without allocating cells. Restore only those
  bindings on exit, preserving writes to all other names. -/
  | withTemporaryBindings (names : List Binding) (body : Body)
  | insertDictEntry (receiver key value : Binding)
  | seq (first rest : Body)
  | branch (test : Lists.Expr) (yes no : Body)
  | branchExpr (test : Lowering.Expr) (yes no : Body)
  | forIn (target : LoopTarget) (iterable : Lists.Expr) (body : Body)
  | forInExpr (target : LoopTarget) (iterable : Lowering.Expr) (body : Body)
  | breakLoop
  | continueLoop
  | define (target : Binding) (declaration : DeclarationId)
  | call (target : Option Binding) (callee : Lists.Expr) (arguments : Arguments)

/-- Capture a slot from the defining activation under its resolved name in the callee. -/
structure FreeName where
  source : Binding
  target : Binding

structure Declaration where
  signature : Signature
  locals : List Binding
  free : List FreeName
  body : Body
  /-- The defining `def` name, independent of the spelling of the callee expression. -/
  sourceName : Option String := none
  /-- This declaration came from source `lambda` syntax, not an unnamed IR declaration. -/
  lambdaSource : Bool := false

/-- Pinned Go names source lambdas `lambda`; an unnamed IR declaration is not
necessarily a source lambda. This name is independent of call and alias sites. -/
def Declaration.callableSourceName (declaration : Declaration) : Option String :=
  if declaration.lambdaSource then some "lambda" else declaration.sourceName

/-- Give reached duplicate and missing-parameter faults the declaration's name.
Generic binders, unnamed declarations and other errors keep their tags. -/
def Declaration.bindingError (declaration : Declaration) : Error → Error
  | .multipleArgumentValues parameter => declaration.sourceName.elim
      (.multipleArgumentValues parameter) fun name => .namedDuplicateArgument name parameter
  | .missingArguments parameters => declaration.sourceName.elim
      (.missingArguments parameters) fun name => .namedMissingArguments name parameters
  | other => other

def Declaration.bind (declaration : Declaration) (defaults : List (Binding × Lists.Value))
    (actual : Actual) : Except Error BoundArguments :=
  (bindArguments declaration.signature defaults actual).mapError declaration.bindingError

/-- Declaration indices are stable across different activations of the same `def`. -/
abbrev Program := Array Declaration

def captureName (state : State) (name : FreeName) : Except Error Capture :=
  match state.slots name.source with
  | none => .error (.missingCapture name.source)
  | some (.owned address) => .ok ⟨name.target, address, name.source.scope == .local⟩
  | some (.captured address localCell) => .ok ⟨name.target, address, localCell⟩

def defaultOperands (program : Program) (id : DeclarationId) : List Lowering.Expr :=
  program[id]?.toList.flatMap fun declaration => declaration.signature.defaulted.map Prod.snd

/-- Allocate an anonymous closure in the defining frame. No language binding
is introduced by allocation; a consuming statement or expression chooses
where the returned value goes. -/
def createClosure (program : Program) (id : DeclarationId)
    (defaults : List Lists.Value) : Meaning Lists.Value :=
  fun state =>
    match program[id]? with
    | none => .error (.unknownDeclaration id) state
    | some declaration =>
      match declaration.free.mapM (captureName state) with
      | .error error => .error error state
      | .ok captures =>
        let address := state.heap.size
        let boundDefaults := (declaration.signature.defaulted.map Prod.fst).zip defaults
        let next := { state with
          heap := state.heap.push ⟨.function ⟨id, captures, boundDefaults⟩, false⟩ }
        .ok (.function address) next

/-- The existing destination-based creation instruction also stores named
`def` results. Expression placement supplies its own (possibly private) target. -/
def define (program : Program) (target : Binding) (id : DeclarationId)
    (defaults : List Lists.Value) : Meaning Flow :=
  fun state => match createClosure program id defaults state with
    | .error error reached => .error error reached
    | .ok value reached => .ok .next (reached.write target value)

abbrev Body.createClosureInto (target : Binding) (id : DeclarationId) : Body := .define target id

def getClosure (address : Address) : Meaning Closure :=
  projectCell address fun
    | .function closure => some closure
    | _ => none

def capturedSlots (captures : List Capture) (binding : Binding) : Option Slot :=
  (captures.find? fun capture => capture.binding == binding).map
    fun capture => .captured capture.address capture.localCell

def activate (state : State) (declaration : Declaration) (captures : List Capture)
    (arguments : List (Binding × Lists.Value)) : State :=
  let frame := { state with bindings := fun _ => none, slots := capturedSlots captures }
  let frame := (declaration.signature.slots ++ declaration.locals).foldl State.allocateSlot frame
  arguments.foldl (fun next (binding, value) =>
    next.write binding value) frame

/-- `id` is the invocation permit consumed by the body continuation. In the
ordinary profile that permit is the linked declaration ID. The recursive
profile uses separate permits; neither a permit nor its consumption changes
the closure's linked declaration or its captures. -/
structure Prepared (available : List DeclarationId) where
  id : Nat
  permitted : id ∈ available
  body : Body

inductive CallPlan (available : List DeclarationId) where
  | closure (prepared : Prepared available)
  | builtin (id : Builtin) (actual : Actual)

/-- Resolve a saved search binding only after argument expansion. Primitive
builtin invocation sees the original search descriptor, not the identity. -/
def prepareBuiltin {available : List DeclarationId} (actual : Actual) : Builtin → Meaning (CallPlan available)
  | .boundSearch address kind receiver => fun state =>
    if state.heap.checkBoundSearch address kind receiver then
      .ok (.builtin (.stringSearch kind receiver) actual) state
    else .error (if state.heap[address]?.isNone then .danglingAddress address else .wrongCellKind address) state
  | id => pure (.builtin id actual)

/-- On a table of size `size`, declaration marks occupy `[size, 2*size)`;
recursive activation permits occupy the interval starting at `2*size`.
Only an in-bounds, marked declaration can take a recursive permit. -/
def activationPermit (size : Nat) (available : List DeclarationId) (code : DeclarationId) :
    Except Error {permit : Nat // permit ∈ available} :=
  if h : code ∈ available then .ok ⟨code, h⟩
  else if code < size && available.contains (size + code) then
    match found : available.find? (fun permit => 2 * size ≤ permit) with
    | some permit => .ok ⟨permit, List.mem_of_find?_eq_some found⟩
    | none => .error (.recursiveActivationLimit code)
  else .error (.recursiveCall code)

@[simp] theorem activationPermit_of_mem (size : Nat) {available : List DeclarationId}
    {code : DeclarationId} (h : code ∈ available) : activationPermit size available code = .ok ⟨code, h⟩ := by
  simp [activationPermit, h]

def prepareExpanded (program : Program) (available : List DeclarationId) (actual : Actual) :
    Lists.Value → Meaning (CallPlan available)
  | .builtin id => prepareBuiltin actual id
  | .function address => do
    let closure ← getClosure address
    match program[closure.declaration]? with
    | none => throw (.unknownDeclaration closure.declaration)
    | some declaration => do
      let permit ← fromExcept (activationPermit program.size available closure.declaration)
      let bound ← fromExcept (declaration.bind closure.defaults actual)
      let assigned ← packArgs declaration.signature bound
      fun state =>
        .ok (.closure ⟨permit.val, permit.property, declaration.body⟩)
          (activate state declaration closure.captures assigned)
  | _ => throw .notCallable

/-- Expand evaluated operands before callability, then check re-entry before binding. -/
def prepare (program : Program) (available : List DeclarationId) (arguments : Arguments) :
    List Lists.Value → Meaning (CallPlan available)
  | callee :: operands => do
    let actual ← arguments.expand operands
    prepareExpanded program available actual callee
  | [] => throw .notCallable

abbrev Body.addIndexExpr := Body.augmentIndexExpr .add

def Body.validateIn (inLoop : Bool) : Body → Except CallStaticError Unit
  | .seq first rest => do
    first.validateIn inLoop
    rest.validateIn inLoop
  | .branch _ yes no => do
    yes.validateIn inLoop
    no.validateIn inLoop
  | .branchExpr test yes no => do
    test.validateCalls
    yes.validateIn inLoop
    no.validateIn inLoop
  | .forIn _ _ body => body.validateIn true
  | .forInExpr _ iterable body => do
    iterable.validateCalls
    body.validateIn true
  | .assignScoped _ _ body | .assignTargetScoped _ body | .evalScoped body => body.validateIn false
  | .withTemporaryBindings _ body => body.validateIn inLoop
  | .breakLoop => if inLoop then pure () else throw .breakOutsideLoop
  | .continueLoop => if inLoop then pure () else throw .continueOutsideLoop
  | .call _ _ arguments => arguments.validate
  | .returnExpr value | .assignExpr _ value | .assignTargetExpr _ value | .evalExpr value
  | .augmentNameExpr _ _ value _ => value.validateCalls
  | .setIndexExpr receiver subscript rhs => do
    rhs.validateCalls
    receiver.validateCalls
    subscript.validateCalls
  | .setFieldExpr _ receiver rhs => do
    rhs.validateCalls
    receiver.validateCalls
  | .augmentIndexExpr _ receiver subscript rhs => do
    receiver.validateCalls
    subscript.validateCalls
    rhs.validateCalls
  | .define .. | .assignIntegerAdd .. | .insertDictEntry .. | .augmentSavedIndex .. | .total _ => pure ()

def Body.validateCalls (body : Body) : Except CallStaticError Unit := body.validateIn false

def Declaration.validate (declaration : Declaration) : Except CallStaticError Unit := do
  declaration.signature.validate
  for (_, value) in declaration.signature.defaulted do
    value.validateCalls
  declaration.body.validateCalls

def validate (program : Program) (body : Body) : Except CallStaticError Unit := do
  for declaration in program do
    declaration.validate
  body.validateCalls

def restoreCaller (caller state : State) : State :=
  { state with slots := caller.slots, bindings := caller.bindings }

def enterTemporaryBindings (names : List Binding) (state : State) : State :=
  { state with
    slots := fun name => if names.contains name then none else state.slots name
    bindings := fun name => if names.contains name then none else state.bindings name }

def restoreTemporaryBindings (names : List Binding) (caller : State) (out : Outcome Flow) : Outcome Flow :=
  let restore := fun (state : State) => { state with
    slots := fun name => if names.contains name then caller.slots name else state.slots name
    bindings := fun name => if names.contains name then caller.bindings name else state.bindings name }
  match out with
  | .ok signal state => .ok signal (restore state)
  | .error error state => .error error (restore state)

/-- The integer `+=` profile uses the scalar addition operation. -/
def applyIntegerAdd (left right : Lists.Value) : Except Error Lists.Value :=
  match left, right with
  | .scalar (.int lhs), .scalar (.int rhs) =>
    ((Starlark.applyBinary .add (.int lhs) (.int rhs)).map Lists.Value.scalar).mapError fun _ =>
      .integerAddType left right
  | _, _ => .error (.integerAddType left right)

/-- Give ordinary scalar errors their assignment tags in the reached state. -/
def applyScalarAugmented (op : AugmentedOp) (left right : Lists.Value) : Meaning Lists.Value :=
  fun state => match Lists.ScalarOp.evalBinary op.binaryOp [left, right] with
    | .ok value => .ok (.scalar value) state
    | .error (.binaryType _) =>
      .error (if op = .add then .integerAddType left right else .augmentedType op left right) state
    | .error error => .error (.augmentedArithmetic error) state

/-- Direct `+=` concatenates immutable sequences with the ordinary bounds.
A list on the left retains the in-place cursor extension path. -/
def applyIndexedAdd : Lists.Value → Lists.Value → Meaning Lists.Value
  | left@(.string _), right@(.string _) | left@(.tuple _), right@(.tuple _) =>
    Lists.ScalarOp.apply (.binary .add) [left, right]
  | .list address, right@(.list _) | .list address, right@(.tuple _)
  | .list address, right@(.dict _) | .list address, right@(.range _)
  | .list address, right@(.stringElems _) | .list address, right@(.stringElemOrds _) => fun state =>
    Outcome.resume (Iteration.extendList address right state) fun () => pure (.list address)
  | left, right => applyScalarAugmented .add left right

/-- The shared operation for direct name and indexed augmentation. Immutable
sequence results use the checked ordinary operations. List addition and
dictionary union have their own in-place cases. -/
def applyAugmented : AugmentedOp → Lists.Value → Lists.Value → Meaning Lists.Value
  | .add, left, right => applyIndexedAdd left right
  | .mul, left@(.string _), right@(.scalar (.int _))
  | .mul, left@(.scalar (.int _)), right@(.string _)
  | .mul, left@(.tuple _), right@(.scalar (.int _))
  | .mul, left@(.scalar (.int _)), right@(.tuple _) =>
    Lists.ScalarOp.apply (.binary .mul) [left, right]
  | .bitOr, .dict left, .dict right => unionDictInPlace left right
  | op, left, right => applyScalarAugmented op left right

inductive IndexedSetOperation where
  | union (left right : Address)
  | difference (left right : Address)
  | intersection (left right : Address)
  | symmetricDifference (left right : Address)

/-- Only list or dictionary destinations select these operations on exact
set pairs. The earlier slot read already checked the index or key. -/
def indexedSetOperation (target : Lists.Value) (op : AugmentedOp) (previous value : Lists.Value) : Option IndexedSetOperation :=
  match target with
  | .list _ | .dict _ =>
    match op, previous, value with
    | .bitOr, .set left, .set right => some (.union left right)
    | .sub, .set left, .set right => some (.difference left right)
    | .bitAnd, .set left, .set right => some (.intersection left right)
    | .bitXor, .set left, .set right => some (.symmetricDifference left right)
    | _, _, _ => none
  | _ => none

def IndexedSetOperation.plan (heap : Heap) : IndexedSetOperation → Except Error (List Lists.Value)
  | .union left right => GoSet.planUnion heap left (some (.set right))
  | .difference left right => GoSet.planDifference heap left (.set right)
  | .intersection left right => GoSet.planIntersection heap left (.set right)
  | .symmetricDifference left right => GoSet.planSymmetricDifference heap left (.set right)

def IndexedSetOperation.apply : IndexedSetOperation → Meaning Lists.Value
  | .union left right => GoSet.unionAt left (some (.set right))
  | .difference left right => GoSet.differenceAt left (.set right)
  | .intersection left right => GoSet.intersectionAt left (.set right)
  | .symmetricDifference left right => GoSet.symmetricDifferenceAt left (.set right)

/-- Do not inspect the store guard here: the set operation allocates before
attempting the saved indexed write. -/
def applyIndexedAugment (target : Lists.Value) (op : AugmentedOp) (previous value : Lists.Value) : Meaning Lists.Value :=
  match indexedSetOperation target op previous value with
  | some operation => operation.apply
  | none => applyAugmented op previous value

/-- The ordinary write uses the saved raw index or key in the reached heap;
neither the target expression nor the old slot is reread. -/
def finishIndexAugment (target index : Lists.Value) (op : AugmentedOp)
    (previous : Lists.Value) (rhs : Outcome Lists.Value) : Outcome Flow :=
  rhs.resume fun value next =>
    Outcome.resume (applyIndexedAugment target op previous value next) fun result next =>
      Outcome.resume (writeIndex target index result next) fun _ => pure .next

/-- Read only the staged bindings, never the current target slot. -/
def savedIndexOperands (state : State) (receiver subscript previous rhs : Binding) :
    Except Error (Lists.Value × Lists.Value × Lists.Value × Lists.Value) := do
  let target ← state.bindingValue receiver
  let index ← state.bindingValue subscript
  let old ← state.bindingValue previous
  let value ← state.bindingValue rhs
  pure (target, index, old, value)

def finishSavedIndexAugment (op : AugmentedOp) (receiver subscript previous rhs : Binding) : Meaning Flow :=
  fun state => match savedIndexOperands state receiver subscript previous rhs with
    | .error error => .error error state
    | .ok (target, index, old, value) => finishIndexAugment target index op old (.ok value state)

inductive NamedSetOperation where
  | union (left right : Address)
  | difference (left right : Address)
  | intersection (left right : Address)
  | symmetricDifference (left right : Address)

/-- Select the exact-set operation for a source-level lexical target. -/
def namedSetOperation : Bool → AugmentedOp → Lists.Value → Lists.Value → Option NamedSetOperation
  | true, .bitOr, .set left, .set right => some (.union left right)
  | true, .sub, .set left, .set right => some (.difference left right)
  | true, .bitAnd, .set left, .set right => some (.intersection left right)
  | true, .bitXor, .set left, .set right => some (.symmetricDifference left right)
  | _, _, _, _ => none

/-- A lexical bytes `+=` reuses direct checked concatenation. Internal
arithmetic and indexed augmentation keep their existing dispatch. -/
def applyNamedAugmented : Bool → AugmentedOp → Lists.Value → Lists.Value → Meaning Lists.Value
  | true, .add, .bytes left, .bytes right => Lists.BinaryConcat.join left right
  | _, op, left, right => applyAugmented op left right

/-- Apply the operation to the saved old value in the RHS's reached state,
and store only a successful result using the ordinary lexical write. -/
def finishNameAugment (named : Bool) (op : AugmentedOp) (target : Binding)
    (previous : Lists.Value) (rhs : Outcome Lists.Value) : Outcome Flow :=
  rhs.resume fun value state =>
    let applied := match namedSetOperation named op previous value with
      | some (.union left right) => GoSet.unionAt left (some (.set right)) state
      | some (.difference left right) => GoSet.differenceAt left (.set right) state
      | some (.intersection left right) => GoSet.intersectionAt left (.set right) state
      | some (.symmetricDifference left right) => GoSet.symmetricDifferenceAt left (.set right) state
      | none => applyNamedAugmented named op previous value state
    Outcome.resume applied fun result next => .ok .next (next.write target result)

def assignIntegerAdd (target left right : Binding) : Meaning Flow := do
  let left ← fun state : State => state.read (.bound left)
  let right ← fun state : State => state.read (.bound right)
  let sum ← fromExcept (applyIntegerAdd left right)
  fun state => .ok .next (state.write target sum)

/-- Insert a dictionary display entry after lowering has staged both operands. -/
def insertDictEntry (receiver key value : Binding) : Meaning Flow := do
  let dictionary ← fun state : State => state.read (.bound receiver)
  let key ← fun state : State => state.read (.bound key)
  let value ← fun state : State => state.read (.bound value)
  insertDisplayEntry dictionary key value
  pure .next

def writeCallResult (target : Option Binding) (value : Lists.Value) : Meaning Flow :=
  fun state => .ok .next (target.elim state fun binding => state.write binding value)

def completeCall (caller : State) (target : Option Binding) : Outcome Flow → Outcome Flow
  | .error error state => .error error (restoreCaller caller state)
  | .ok flow state =>
    let value := match flow with
      | .returned result => result
      | _ => .scalar .none
    writeCallResult target value (restoreCaller caller state)

end Silmaril.Languages.Starlark.Functions
