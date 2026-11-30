module

public import Silmaril.Compiler.C.Flow.Defs
public import Silmaril.Cerberus.Mem.Layout.Defs

/-! Read-only compact layout for the pinned Cerberus LP64 model. Object IDs name
live entries supplied by the caller. Byte displacements are relative to the
start of naturally aligned objects. -/

@[expose] public section
namespace Silmaril.Compiler.C.Compact.Layout

open Silmaril.Cerberus

inductive SignedType where
  | schar
  | sint
  deriving DecidableEq, Repr

def SignedType.width : SignedType → Nat
  | .schar => 1
  | .sint => 4

def SignedType.integerType : SignedType → IntegerType
  | .schar => .signed .ichar
  | .sint => .signed .int

def SignedType.ctype (ty : SignedType) : Ctype :=
  .mk [] (.basic (.integer ty.integerType))

def SignedType.fits (ty : SignedType) (value : Int) : Bool :=
  match Mem.Concrete.integerBounds ty.integerType with
  | some (lo, hi) => decide (lo ≤ value ∧ value ≤ hi)
  | none => false

/-- The schema has a signed-char prefix and a signed-int value. The third
member of the padded fixture requires additional tail padding. -/
inductive Slab where
  | pair
  | padded
  deriving DecidableEq, Repr

inductive Field where
  | prefix
  | value
  | tail
  deriving DecidableEq, Repr

def Field.name : Field → String
  | .prefix => "prefix"
  | .value => "value"
  | .tail => "tail"

structure Member where
  ty : SignedType
  offset : Nat
  deriving DecidableEq, Repr

def Slab.size : Slab → Nat
  | .pair => 8
  | .padded => 12

def Slab.align (_ : Slab) : Nat := 4

def Slab.member : Slab → Field → Option Member
  | _, .prefix => some ⟨.schar, 0⟩
  | _, .value => some ⟨.sint, 4⟩
  | .padded, .tail => some ⟨.schar, 8⟩
  | .pair, .tail => none

def Slab.fields : Slab → List Field
  | .pair => [.prefix, .value]
  | .padded => [.prefix, .value, .tail]

/-- The corresponding ordinary, unqualified Cerberus struct declaration. -/
def Slab.tagDefinition (shape : Slab) : TagDefinition :=
  .struct (shape.fields.filterMap fun field =>
    (shape.member field).map fun member =>
      (⟨.unknown, field.name⟩, .mk [], none, ⟨false, false, false⟩, member.ty.ctype)) none

def Slab.tags (shape : Slab) (tag : Sym) : Mem.Concrete.Tags :=
  { definitions := Map.ofList [(tag, .unknown, shape.tagDefinition)] }

structure StructRef where
  object : Nat
  tag : Nat
  shape : Slab
  deriving DecidableEq, Repr

structure FieldLocation where
  parent : StructRef
  field : Field
  member : Member
  deriving DecidableEq, Repr

structure ArrayPtr where
  object : Nat
  elem : SignedType
  displacement : Nat
  deriving DecidableEq, Repr

/-- Absent cells are uninitialized. A missing object ID has no live object.
Slab padding has no field observation. -/
inductive Object where
  | struct (tag : Nat) (shape : Slab) (cells : Field → Option Int)
  | array (elem : SignedType) (cells : List (Option Int))

inductive Value where
  | signed (ty : SignedType) (value : Int)
  | size (bytes : Nat)
  | pointer (ptr : ArrayPtr)
  deriving DecidableEq, Repr

structure Slot where
  ty : SignedType
  value : Int
  deriving DecidableEq, Repr

structure State where
  objects : Nat → Option Object
  slots : Nat → Option Slot := fun _ => none

inductive Stop where
  | missingObject | identityMismatch | typeMismatch | missingMember
  | invalidExtent | outOfBounds | unaligned | displacementOverflow
  | uninitialized | signedRange | missingSlot | occupiedSlot
  deriving DecidableEq, Repr

def readSigned (ty : SignedType) : Option Int → Except Stop Value
  | none => .error .uninitialized
  | some value =>
    if ty.fits value then .ok (.signed ty value) else .error .signedRange

def locateMember (state : State) (ref : StructRef) (field : Field) :
    Except Stop (FieldLocation × Option Int) := do
  let some object := state.objects ref.object | throw .missingObject
  let .struct tag shape cells := object | throw .typeMismatch
  unless tag = ref.tag do throw .identityMismatch
  unless shape = ref.shape do throw .typeMismatch
  let some member := shape.member field | throw .missingMember
  .ok (⟨ref, field, member⟩, cells field)

def readMember (state : State) (ref : StructRef) (field : Field) : Except Stop Value := do
  let (location, observed) ← locateMember state ref field
  readSigned location.member.ty observed

/-- The prototype admits extents and signed byte displacements representable
by LP64 ptrdiff_t. Conversion to Nat happens only after the range check. -/
def maxDisplacement : Nat := 2^63 - 1

def fitsDisplacement (delta : Int) : Bool :=
  decide (-((maxDisplacement : Int) + 1) ≤ delta ∧ delta ≤ (maxDisplacement : Int))

def arrayCells (state : State) (ptr : ArrayPtr) : Except Stop (List (Option Int)) := do
  let some object := state.objects ptr.object | throw .missingObject
  let .array elem cells := object | throw .typeMismatch
  unless elem = ptr.elem do throw .typeMismatch
  let extent := cells.length * elem.width
  unless 0 < extent ∧ extent ≤ maxDisplacement do throw .invalidExtent
  unless ptr.displacement ≤ extent do throw .outOfBounds
  unless ptr.displacement % elem.width = 0 do throw .unaligned
  .ok cells

def offset (state : State) (ptr : ArrayPtr) (index : Int) : Except Stop ArrayPtr := do
  let cells ← arrayCells state ptr
  let delta := index * ptr.elem.width
  let next := (ptr.displacement : Int) + delta
  if !(fitsDisplacement index && fitsDisplacement delta) then .error .displacementOverflow
  else if 0 ≤ next ∧ next ≤ (cells.length * ptr.elem.width : Nat) then
    .ok { ptr with displacement := next.toNat }
  else .error .outOfBounds

def load (state : State) (ptr : ArrayPtr) : Except Stop Value := do
  let cells ← arrayCells state ptr
  if ptr.displacement < cells.length * ptr.elem.width then
    let some observed := cells[ptr.displacement / ptr.elem.width]? | throw .outOfBounds
    readSigned ptr.elem observed
  else .error .outOfBounds

structure Decl where
  slot : Nat
  ty : SignedType
  deriving DecidableEq, Repr

inductive Expr where
  | member (ref : StructRef) (field : Field)
  | sizeof (shape : Slab)
  | offsetof (shape : Slab) (field : Field)
  | offset (ptr : ArrayPtr) (index : Int)
  | read (ptr : ArrayPtr) (index : Int)
  | local (slot : Nat)
  deriving DecidableEq, Repr

def readSlot (slots : Nat → Option Slot) (slot : Nat) : Except Stop Value :=
  match slots slot with
  | some entry => readSigned entry.ty (some entry.value)
  | none => .error .missingSlot

def evalValue (expr : Expr) (state : State) : Except Stop Value :=
  match expr with
  | .member ref field => readMember state ref field
  | .sizeof shape => .ok (.size shape.size)
  | .offsetof shape field =>
    match shape.member field with
    | some member => .ok (.size member.offset)
    | none => .error .missingMember
  | .offset ptr index => (offset state ptr index).map .pointer
  | .read ptr index => do load state (← offset state ptr index)
  | .local slot => readSlot state.slots slot

def initSlot (slots : Nat → Option Slot) (decl : Decl) (value : Value) :
    Except Stop (Nat → Option Slot) := do
  let .signed ty val := value | throw .typeMismatch
  unless ty = decl.ty do throw .typeMismatch
  unless ty.fits val do throw .signedRange
  if (slots decl.slot).isSome then throw .occupiedSlot
  return fun slot => if slot = decl.slot then some ⟨ty, val⟩ else slots slot

def truthValue : Value → Except Stop Bool
  | .signed ty value =>
    if ty.fits value then .ok (value != 0) else .error .signedRange
  | .size _ | .pointer _ => .error .typeMismatch

def semantics : Flow.Semantics Decl Expr State Value Stop where
  eval expr state := (evalValue expr state).map (·, state)
  initLocal decl value state :=
    (initSlot state.slots decl value).map fun slots => ((), { state with slots })
  truth value state := (truthValue value).map (·, state)

/-- A single admitted field and a private local store form the continuation
interface. The byte coordinate is determined by the projected field's schema. -/
structure Projection where
  ref : StructRef
  field : Field
  member : Member

structure FieldState where
  observed : Option Int
  slots : Nat → Option Slot := fun _ => none

inductive FieldExpr where
  | read
  | local (slot : Nat)

def Projection.StateRel (view : Projection) (src : State) (dst : FieldState) : Prop :=
  ∃ cells, src.objects view.ref.object = some (.struct view.ref.tag view.ref.shape cells) ∧
    view.ref.shape.member view.field = some view.member ∧
    cells view.field = dst.observed ∧ src.slots = dst.slots

inductive Projection.ExprRel (view : Projection) : Expr → FieldExpr → Prop where
  | read : ExprRel view (.member view.ref view.field) .read
  | local (slot : Nat) : ExprRel view (.local slot) (.local slot)

def Projection.semantics (view : Projection) : Flow.Semantics Decl FieldExpr FieldState Value Stop where
  eval expr state :=
    let result := match expr with
      | .read => readSigned view.member.ty state.observed
      | .local slot => readSlot state.slots slot
    result.map (·, state)
  initLocal decl value state :=
    (initSlot state.slots decl value).map fun slots => ((), { state with slots })
  truth value state := (truthValue value).map (·, state)

/-- Feed a field observation through checked local initialization and then a
continuation in the shared flow language. -/
def Projection.readBody (view : Projection) (decl : Decl) (rest : Flow.Stmt Decl Expr) :
    Flow.Body Decl Expr :=
  ⟨[(decl, .member view.ref view.field)], rest⟩

def FieldExpr.readBody (decl : Decl) (rest : Flow.Stmt Decl FieldExpr) :
    Flow.Body Decl FieldExpr :=
  ⟨[(decl, .read)], rest⟩

end Silmaril.Compiler.C.Compact.Layout
