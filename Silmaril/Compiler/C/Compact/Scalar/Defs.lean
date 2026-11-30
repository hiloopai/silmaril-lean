module

public import Silmaril.Compiler.C.Sem.C0.Defs
public import Silmaril.Compiler.C.Flow.Defs

/-! LP64 integer constants, initialized slots and explicit casts. Signed casts
outside the destination range are outside this fragment. -/

@[expose] public section
namespace Silmaril.Compiler.C.Compact.Scalar

open Silmaril.Cerberus Silmaril.Cerberus.Ail
open Silmaril.Compile.C Silmaril.Compile.C.Sem

abbrev Stop := C0.Stop

def slotLimit : Nat := 256
def expressionLimit : Nat := 256

inductive IntType where
  | schar | uchar | int | uint | long | ulong
  deriving DecidableEq, Repr

def IntType.cInteger : IntType → IntegerType
  | .schar => .signed .ichar
  | .uchar => .unsigned .ichar
  | .int => .signed .int
  | .uint => .unsigned .int
  | .long => .signed .long
  | .ulong => .unsigned .long

def IntType.bytes (ty : IntType) : Nat := (intLayout ty.cInteger).1
def IntType.signed (ty : IntType) : Bool := (intLayout ty.cInteger).2
def IntType.inRange (ty : IntType) : Int → Bool := C0.inRange ty.bytes ty.signed
def IntType.ctype (ty : IntType) : Ctype := .mk [] (.basic (.integer ty.cInteger))

/-- The input is already a mathematical value of the operand's type. -/
def IntType.castDefined (destination : IntType) (value : Int) : Bool :=
  !destination.signed || destination.inRange value

def IntType.cast (destination : IntType) (value : Int) : Except C0.Stop Int :=
  if destination.castDefined value then C0.convTo (ofIntegerType destination.cInteger) value
  else .error (.unsupported "compact scalar signed cast outside destination range")

/-- Canonical decimal tokens use no suffix, U, L or UL. Narrow values are
introduced by casts or read from initialized slots. -/
def IntType.literalFits (ty : IntType) (value : Int) : Bool :=
  match ty with
  | .schar | .uchar => false
  | _ => 0 ≤ value && ty.inRange value

def IntType.suffix : IntType → Option IntegerSuffix
  | .uint => some .u
  | .long => some .l
  | .ulong => some .ul
  | _ => none

inductive ErasedExpr where
  | literal (ty : IntType) (value : Int)
  | slot (ty : IntType) (index : Nat)
  | cast (destination : IntType) (operand : ErasedExpr)
  deriving DecidableEq, Repr

def ErasedExpr.type : ErasedExpr → IntType
  | .literal ty _ | .slot ty _ | .cast ty _ => ty

/-- A slot index whose lookup in the lexical scope has the stated integer type. -/
abbrev Slot (scope : List IntType) (ty : IntType) := {index : Nat // scope[index]? = some ty}

def Slot.here {scope : List IntType} {ty : IntType} : Slot (ty :: scope) ty := ⟨0, rfl⟩

def Slot.there {scope : List IntType} {ty : IntType} (head : IntType)
    (slot : Slot scope ty) : Slot (head :: scope) ty :=
  ⟨slot.val + 1, by simpa using slot.property⟩

def Slot.weaken {scope : List IntType} {ty : IntType} (extra : List IntType)
    (slot : Slot scope ty) : Slot (scope ++ extra) ty :=
  ⟨slot.val, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot.property).1).trans
    slot.property⟩

abbrev Renaming (source target : List IntType) :=
  ∀ {ty : IntType}, Slot source ty → Slot target ty

abbrev Env (scope : List IntType) := ∀ {ty : IntType}, Slot scope ty → Option Int

def Env.ofRead {scope : List IntType} (read : Nat → Option Int) : Env scope :=
  fun {_} slot => read slot.val

def Env.project {source target : List IntType} (rename : Renaming source target)
    (env : Env target) : Env source :=
  fun {_} slot => env (rename slot)

inductive Expr (scope : List IntType) : IntType → Type where
  | literal (ty : IntType) (value : Int) (fits : ty.literalFits value = true) : Expr scope ty
  | slot {ty : IntType} (index : Slot scope ty) : Expr scope ty
  | cast (destination : IntType) {source : IntType} (operand : Expr scope source) : Expr scope destination

def Expr.rename {source target : List IntType} (rename : Renaming source target) :
    {ty : IntType} → Expr source ty → Expr target ty
  | _, .literal ty value fits => .literal ty value fits
  | _, .slot index => .slot (rename index)
  | _, .cast ty operand => .cast ty (operand.rename rename)

/-- Flow and the fixture codec carry the expression without its scope index. -/
def Expr.erase {scope : List IntType} : {ty : IntType} → Expr scope ty → ErasedExpr
  | _, .literal ty value _ => .literal ty value
  | ty, .slot index => .slot ty index.val
  | _, .cast ty operand => .cast ty operand.erase

def ErasedExpr.depth : ErasedExpr → Nat
  | .literal .. | .slot .. => 1
  | .cast _ operand => operand.depth + 1

def ErasedExpr.scoped (scope : List IntType) : ErasedExpr → Bool
  | .literal ty value => ty.literalFits value
  | .slot ty index => scope[index]? == some ty
  | .cast _ operand => operand.scoped scope

def ErasedExpr.checkScope (scope : List IntType) (expr : ErasedExpr) : Except Stop Unit :=
  if scope.length ≤ slotLimit && expr.depth ≤ expressionLimit then
    if expr.scoped scope then .ok ()
    else .error (.unsupported "compact scalar literal or slot outside typed scope")
  else .error (.unsupported "compact scalar scope or expression limit")

def ErasedExpr.reify (scope : List IntType) : (expr : ErasedExpr) →
    Except Stop {typed : Expr scope expr.type // typed.erase = expr}
  | .literal ty value =>
    if fits : ty.literalFits value = true then .ok ⟨.literal ty value fits, rfl⟩
    else .error (.unsupported "compact scalar literal or slot outside typed scope")
  | .slot ty index =>
    if found : scope[index]? = some ty then .ok ⟨.slot ⟨index, found⟩, rfl⟩
    else .error (.unsupported "compact scalar literal or slot outside typed scope")
  | .cast ty child => do
    let typed ← child.reify scope
    return ⟨.cast ty typed.val, congrArg (ErasedExpr.cast ty) typed.property⟩

/-- Static admission for a template fill. The limits apply before reifying slots. -/
def ErasedExpr.admit (scope : List IntType) (expected : IntType) (expr : ErasedExpr) :
    Except Stop (Expr scope expected) :=
  if scope.length ≤ slotLimit && expr.depth ≤ expressionLimit then do
    let typed ← expr.reify scope
    if same : expr.type = expected then return same ▸ typed.val
    else throw (.unsupported "compact scalar result type mismatch")
  else .error (.unsupported "compact scalar scope or expression limit")

/-- Check the result for a signed-`int` consumer. A conversion is an explicit cast. -/
def ErasedExpr.asSignedInt (scope : List IntType) (expr : ErasedExpr) :
    Except Stop (Expr scope .int) :=
  expr.admit scope .int

def IntType.readSlot (ty : IntType) (input : Option Int) : Except Stop Int := do
  let some value := input | throw (.unsupported "missing compact scalar slot")
  if ty.inRange value then return value
  else throw (.unsupported "compact scalar slot outside its type range")

/-- A successful slot read supplies a value in its annotated type. A missing
or ill-typed input and a rejected cast are fragment stops. -/
def ErasedExpr.eval (read : Nat → Option Int) : ErasedExpr → Except C0.Stop Int
  | .literal ty value =>
      if ty.literalFits value then .ok value
      else .error (.unsupported "invalid compact scalar literal")
  | .slot ty index => ty.readSlot (read index)
  | .cast destination operand => do destination.cast (← operand.eval read)

def Expr.eval {scope : List IntType} (env : Env scope) :
    {ty : IntType} → Expr scope ty → Except Stop Int
  | _, .literal _ value _ => .ok value
  | ty, .slot index => ty.readSlot (env index)
  | _, .cast ty operand => do ty.cast (← operand.eval env)

/-- Candidate dynamic side condition for templates. Check scope separately. -/
def ErasedExpr.defined (read : Nat → Option Int) (expr : ErasedExpr) : Prop :=
  ∃ value, expr.eval read = .ok value

def Expr.defined {scope : List IntType} {ty : IntType} (env : Env scope)
    (expr : Expr scope ty) : Prop :=
  ∃ value, expr.eval env = .ok value

def IntType.ailCategory (ty : IntType) : GenTypeCategory :=
  .rvalue (.basic (.integer (.concrete ty.cInteger)))

/-- Construct the canonical Ail expression for a scoped tree. The caller
supplies the slot symbols and must relate their C0 values to slot reads. -/
def ErasedExpr.toAil (symbol : Nat → Sym) : ErasedExpr → TypedExpression
  | .literal ty value => .mk ty.ailCategory [] .unknown
      (.const (.integer (.iconstant value .decimal ty.suffix)))
  | .slot ty index => .mk ty.ailCategory [] .unknown
      (.rvalue (.mk (.lvalue ⟨false, false, false⟩ ty.ctype false) [] .unknown (.ident (symbol index))))
  | .cast ty operand => .mk ty.ailCategory [] .unknown
      (.cast ⟨false, false, false⟩ ty.ctype (operand.toAil symbol))

abbrev Decl := IntType

structure Value where
  type : IntType
  integer : Int
  deriving DecidableEq, Repr

/-- Initialized slots of a normalized activation, in declaration order. -/
abbrev State := Array Value

def State.scope (state : State) : List IntType := state.toList.map (·.type)
def State.read (state : State) (index : Nat) : Option Int := state[index]?.map (·.integer)
def State.env (state : State) : Env state.scope := Env.ofRead state.read

/-- Appending a declaration requires a representable value of the declared
type. Put the cast in the initializer when a conversion is needed. -/
def semantics : Flow.Semantics Decl ErasedExpr State Value Stop where
  eval expr state := do
    expr.checkScope state.scope
    let value ← expr.eval state.read
    return (⟨expr.type, value⟩, state)
  initLocal decl value state := do
    unless state.size < slotLimit do throw (.unsupported "compact scalar slot limit")
    unless value.type = decl && decl.inRange value.integer do
      throw (.unsupported "compact scalar declaration type or value mismatch")
    return ((), state.push value)
  truth value state :=
    if value.type.inRange value.integer then .ok (value.integer != 0, state)
    else .error (.unsupported "compact scalar condition outside its type range")

/-- Observe fallthrough, stop, or a representable signed-`int` result. -/
def observeSignedInt : Except Stop (Flow.Control Value × State) → Except Stop (Option Int)
  | .ok (.next, _) => .ok none
  | .ok (.returned value, _) =>
    if value.type = .int && IntType.int.inRange value.integer then .ok (some value.integer)
    else .error (.unsupported "compact scalar return is not a signed int")
  | .error stop => .error stop

/-- A local expression replacement that preserves type, scope and evaluation.
The bound leaves room for the inserted cast. -/
inductive ErasedExpr.Rel : ErasedExpr → ErasedExpr → Prop where
  | same (expr : ErasedExpr) : Rel expr expr
  | castSelf {expr : ErasedExpr} (room : expr.depth < expressionLimit) :
      Rel (.cast expr.type expr) expr

end Silmaril.Compiler.C.Compact.Scalar
