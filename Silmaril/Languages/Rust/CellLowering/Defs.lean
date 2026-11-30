module

public import Silmaril.Languages.Rust.Syntax.Defs
public import Silmaril.Semantics.Rust.RustBelt.Defs

/-! A straight-line direct-call fragment with explicit RustBelt primitive imports. -/

@[expose] public section

namespace Silmaril.Languages.Rust.CellLowering

open Silmaril.Semantics.Rust

/-- Sorts in the fragment's closed type namespace. -/
inductive ValueType where
  | cellRef
  | sharedRef
  | word
  | unit
  deriving DecidableEq, Repr

/-- Typed entry inputs and evaluated call operands. References carry model handles. -/
inductive Value where
  | cellRef (handle : RustBelt.Handle)
  | sharedRef (handle : RustBelt.Handle)
  | word (value : RustBelt.Word)
  | unit
  deriving DecidableEq, Repr

def Value.sort : Value → ValueType
  | .cellRef _ => .cellRef
  | .sharedRef _ => .sharedRef
  | .word _ => .word
  | .unit => .unit

/-- Closed type interpretation for `&Cell<i32>`, `&i32`, `i32`, and `()`.
Explicit lifetimes and `&mut` are excluded. The caller supplies the Rust
name-resolution assumption that `Cell` denotes `core::cell::Cell` and `i32` the
primitive. -/
def ValueType.ofTy : Ty → Option ValueType
  | .path _ name [] => if name.text == "i32" then some .word else none
  | .ref _ none .immutable (.path _ name [.path _ elem []]) =>
    if name.text == "Cell" && elem.text == "i32" then some .cellRef else none
  | .ref _ none .immutable (.path _ name []) =>
    if name.text == "i32" then some .sharedRef else none
  | .unit _ => some .unit
  | _ => none

def ValueType.ofReturn (ty : Option Ty) : Option ValueType :=
  match ty with
  | none => some .unit
  | some ty => ofTy ty

structure Signature where
  params : List ValueType
  result : ValueType
  deriving DecidableEq, Repr

/-- Operations at the admitted import boundary. `sharedWrite` requests the
model's forbidden write through an ordinary shared reference. -/
inductive Primitive where
  | get
  | set
  | read
  | sharedWrite
  deriving DecidableEq, Repr

def Primitive.signature : Primitive → Signature
  | .get => ⟨[.cellRef], .word⟩
  | .set => ⟨[.cellRef, .word], .unit⟩
  | .read => ⟨[.sharedRef], .word⟩
  | .sharedWrite => ⟨[.sharedRef, .word], .unit⟩

def Signature.matches (signature : Signature) (item : FnItem) : Bool :=
  item.typeParams.isEmpty &&
    (item.params.map (fun param => ValueType.ofTy param.ty) == signature.params.map some) &&
    (ValueType.ofReturn item.returnTy == some signature.result)

/-- The linker identifies a function by name and assigns its primitive contract. -/
structure Binding where
  name : String
  primitive : Primitive
  deriving DecidableEq, Repr

structure Linkage where
  /-- The free functions in the entry's term namespace, including the entry. -/
  items : List FnItem
  bindings : List Binding

abbrev Locals := List (String × Value)

inductive ErrorCode where
  | unsupportedEntry
  | duplicateParameter
  | wrongEntryArity
  | wrongEntryType
  | unsupportedStatement
  | expectedDirectCall
  | unexpectedTypeArguments
  | shadowedImport
  | unresolvedImport
  | ambiguousImport
  | unresolvedDeclaration
  | ambiguousDeclaration
  | wrongImportSignature
  | wrongArity
  | unsupportedOperand
  | unresolvedOperand
  | literalOutOfRange
  | wrongArgumentType
  | wrongResultType
  deriving DecidableEq, Repr

structure SourceError where
  span : Span
  code : ErrorCode
  deriving DecidableEq, Repr

/-- Resolve by identifier text in the supplied term namespace. Local parameters
shadow imports. Both the explicit binding and its source declaration must be
unique; only the declaration's signature is checked (its body is ignored). -/
def Linkage.resolve (linkage : Linkage) (locals : Locals) (name : Ident) :
    Except SourceError Binding := do
  if locals.any (fun entry => entry.1 == name.text) then
    throw ⟨name.span, .shadowedImport⟩
  let binding ← match linkage.bindings.filter (fun binding => binding.name == name.text) with
    | [] => throw ⟨name.span, .unresolvedImport⟩
    | [binding] => pure binding
    | _ => throw ⟨name.span, .ambiguousImport⟩
  match linkage.items.filter (fun item => item.name.text == name.text) with
  | [] => throw ⟨name.span, .unresolvedDeclaration⟩
  | [item] =>
    if binding.primitive.signature.matches item then pure binding
    else throw ⟨name.span, .wrongImportSignature⟩
  | _ => throw ⟨name.span, .ambiguousDeclaration⟩

/-- Check the entry's monomorphic interface and bind its ordered parameter inputs.
Reference inputs keep their declared sort even if a handle fails at runtime. -/
def openEntry (item : FnItem) (inputs : List Value) : Except SourceError (Locals × ValueType) := do
  let result ← match ValueType.ofReturn item.returnTy with
    | some .word => pure ValueType.word
    | some .unit => pure ValueType.unit
    | _ => throw ⟨item.span, .unsupportedEntry⟩
  if !item.typeParams.isEmpty then throw ⟨item.span, .unsupportedEntry⟩
  let names := item.params.map (fun param => param.binder.name.text)
  if ¬ names.Nodup then throw ⟨item.span, .duplicateParameter⟩
  if item.params.length != inputs.length then throw ⟨item.span, .wrongEntryArity⟩
  if item.params.map (fun param => ValueType.ofTy param.ty) != inputs.map (some ∘ Value.sort) then
    throw ⟨item.span, .wrongEntryType⟩
  return (names.zip inputs, result)

def ungroup : Expr → Expr
  | .paren _ inner => ungroup inner
  | expr => expr

/-- Only direct calls to monomorphic free-function paths are admitted. -/
def callParts (expr : Expr) : Except SourceError (Ident × List Expr) :=
  match ungroup expr with
  | .call _ callee operands =>
    match ungroup callee with
    | .path _ name [] => .ok (name, operands)
    | .path span _ (_ :: _) => .error ⟨span, .unexpectedTypeArguments⟩
    | _ => .error ⟨callee.span, .expectedDirectCall⟩
  | _ => .error ⟨expr.span, .expectedDirectCall⟩

/-- Operands are bare parameter paths, unit, or nonnegative decimal `i32`
literals. Parameter words already carry their full 32-bit representation. -/
def readOperand (locals : Locals) (expr : Expr) : Except SourceError Value :=
  match ungroup expr with
  | .path _ name [] =>
    match locals.lookup name.text with
    | some value => .ok value
    | none => .error ⟨name.span, .unresolvedOperand⟩
  | .unit _ => .ok .unit
  | .natLit span digits =>
    let decimal := if digits.toList.head?.any Char.isDigit then
        (String.ofList (digits.toList.filter (· != '_'))).toNat?
      else none
    match decimal with
    | some n =>
      if n < 2 ^ 31 then .ok (.word (BitVec.ofNat 32 n))
      else .error ⟨span, .literalOutOfRange⟩
    | none => .error ⟨span, .unsupportedOperand⟩
  | _ => .error ⟨expr.span, .unsupportedOperand⟩

/-- Exact operand shapes admitted by each primitive. Slot lookup and permission
checking are performed later by the model. -/
def Primitive.action : Primitive → List Value → Option RustBelt.Action
  | .get, [.cellRef handle] => some ⟨handle, .get⟩
  | .set, [.cellRef handle, .word value] => some ⟨handle, .set value⟩
  | .read, [.sharedRef handle] => some ⟨handle, .read⟩
  | .sharedWrite, [.sharedRef handle, .word value] => some ⟨handle, .write value⟩
  | _, _ => none

structure LocatedCall where
  span : Span
  binding : Binding
  args : List Value
  action : RustBelt.Action
  deriving DecidableEq, Repr

abbrev Plan := List LocatedCall

/-- A source call resolves a checked binding and supplies its exact native operands. -/
inductive Call (linkage : Linkage) (locals : Locals) (expr : Expr) : LocatedCall → Prop
  | direct {name : Ident} {operands : List Expr} {binding : Binding} {args : List Value}
      {action : RustBelt.Action}
      (parts : callParts expr = .ok (name, operands))
      (resolved : linkage.resolve locals name = .ok binding)
      (evaluated : operands.mapM (readOperand locals) = .ok args)
      (typed : binding.primitive.action args = some action) :
      Call linkage locals expr ⟨expr.span, binding, args, action⟩

def isUnit (expr : Expr) : Bool :=
  match ungroup expr with
  | .unit _ => true
  | _ => false

inductive Tail (linkage : Linkage) (locals : Locals) : ValueType → Option Expr → Plan → Prop
  | absent : Tail linkage locals .unit none []
  | unit {expr : Expr} (h : isUnit expr = true) : Tail linkage locals .unit (some expr) []
  | call {expr : Expr} {result : ValueType} {call : LocatedCall}
      (checked : Call linkage locals expr call)
      (typed : call.binding.primitive.signature.result = result) :
      Tail linkage locals result (some expr) [call]

/-- Call statements discard their Rust result. Replay records one observation
per call, including statements, in execution order. -/
inductive Body (linkage : Linkage) (locals : Locals) (result : ValueType) :
    List Stmt → Option Expr → Plan → Prop
  | tail {tail : Option Expr} {calls : Plan} (checked : Tail linkage locals result tail calls) :
      Body linkage locals result [] tail calls
  | empty {span : Span} {stmts : List Stmt} {tail : Option Expr} {calls : Plan}
      (rest : Body linkage locals result stmts tail calls) :
      Body linkage locals result (.empty span :: stmts) tail calls
  | call {span : Span} {expr : Expr} {call : LocatedCall} {stmts : List Stmt}
      {tail : Option Expr} {calls : Plan}
      (checked : Call linkage locals expr call)
      (rest : Body linkage locals result stmts tail calls) :
      Body linkage locals result (.exprSemi span expr :: stmts) tail (call :: calls)

/-- A checked entry interface and a syntax-directed derivation for its block. -/
inductive Lowers (linkage : Linkage) (entry : FnItem) (inputs : List Value) : Plan → Prop
  | body {locals : Locals} {result : ValueType} {calls : Plan}
      (opened : openEntry entry inputs = .ok (locals, result))
      (checked : Body linkage locals result entry.body.stmts entry.body.tail calls) :
      Lowers linkage entry inputs calls

/-- The source import host is invoked by resolved function name and typed operands. -/
abbrev Host := RustBelt.State → String → List Value →
  Except RustBelt.Fault (RustBelt.State × RustBelt.Observation)

/-- The explicit contract for linking a host. Each resolved, well-shaped call
agrees with its primitive on the state, observation, and fault. -/
def Host.Agrees (host : Host) (linkage : Linkage) : Prop :=
  ∀ (state : RustBelt.State) {locals : Locals} {name : Ident} {binding : Binding}
      {args : List Value} {action : RustBelt.Action},
    linkage.resolve locals name = .ok binding →
    binding.primitive.action args = some action →
    host state binding.name args = RustBelt.step state action

def Plan.runHost (host : Host) (state : RustBelt.State) :
    Plan → Except RustBelt.Fault (RustBelt.State × List RustBelt.Observation)
  | [] => .ok (state, [])
  | call :: calls => do
    let (next, observation) ← host state call.binding.name call.args
    let (final, observations) ← runHost host next calls
    return (final, observation :: observations)

def Plan.actions (plan : Plan) : List RustBelt.Action :=
  plan.map LocatedCall.action

/-- Native replay runs after source checking and returns the model's first fault. -/
def Plan.replay (plan : Plan) (state : RustBelt.State) :
    Except RustBelt.Fault (RustBelt.State × List RustBelt.Observation) :=
  RustBelt.run state plan.actions

end Silmaril.Languages.Rust.CellLowering
