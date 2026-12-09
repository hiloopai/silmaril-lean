module

public import Silmaril.Languages.Python.Core.Module.TupleDispatch.Defs

/-! # Exact Python dictionary entries and calls -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Module.Dictionary

abbrev Atom := TupleDispatch.Element
abbrev Entry := Atom × Atom

/-- Replacing an equal key keeps its original tag and position. -/
def insertEntry {Value : Type} (entry : Atom × Value) : List (Atom × Value) → List (Atom × Value)
  | [] => [entry]
  | first :: rest =>
    if first.1.equal entry.1 then (first.1, entry.2) :: rest
    else first :: insertEntry entry rest

abbrev insert : Entry → List Entry → List Entry := insertEntry

def build (display : List Entry) : List Entry :=
  display.foldl (fun entries entry => insert entry entries) []

def lookup (entries : List Entry) (key : Atom) : Option Atom :=
  Core.Module.dictionaryLookup TupleDispatch.Element.equal entries key

/-- Erase an equal key without changing the other entries' order. -/
def erase (entries : List Entry) (key : Atom) : Option (List Entry) :=
  (lookup entries key).map fun _ => entries.filter fun entry => !entry.1.equal key

def Entry.equal (left right : Entry) : Bool :=
  left.1.equal right.1 && left.2.equal right.2

/-- Exact dictionaries have one value for each key. Compare the pairs in
both directions so their insertion orders play no role. -/
def equalContents (left right : List Entry) : Bool :=
  left.all (fun entry => right.any (entry.equal ·)) &&
    right.all (fun entry => left.any (entry.equal ·))

inductive ViewKind where
  | keys
  | values
  | items
  deriving DecidableEq, Repr

def ViewKind.name : ViewKind → String
  | .keys => "keys"
  | .values => "values"
  | .items => "items"

structure Object where
  address : Nat
  deriving DecidableEq, Repr

/-- A namespace can retain an exact dictionary reference as well as a
stock scalar or text value. The referenced contents stay in the heap. -/
inductive NamespaceValue where
  | atom (value : Atom)
  | dictionary (object : Object)
  | linkedClass (address : Nat)
  /-- The stock empty tuple, used by the bounded class-body epilogue. -/
  | emptyTuple
  | buildClass
  deriving DecidableEq, Repr

abbrev NamespaceEntry := Atom × NamespaceValue

def namespaceLookup (entries : List NamespaceEntry) (key : Atom) : Option NamespaceValue :=
  Core.Module.dictionaryLookup TupleDispatch.Element.equal entries key

def NamespaceValue.atom? : NamespaceValue → Option Atom
  | .atom value => some value
  | .dictionary _ | .linkedClass _ | .emptyTuple | .buildClass => none

inductive Argument where
  | literal (value : Atom)
  | global (name : String)

inductive SequenceKind where
  | list
  | tuple
  deriving DecidableEq, Repr

inductive UpdateItem (element : Type) where
  | element (value : element)
  | sequence (kind : SequenceKind) (items : List element)
  deriving DecidableEq, Repr

/-- A prepared stock update operand with at most two display levels. -/
structure UpdateSequence (element : Type) where
  kind : SequenceKind
  items : List (UpdateItem element)
  deriving DecidableEq, Repr

def UpdateItem.mapM {m : Type → Type} [Monad m] {α β : Type}
    (read : α → m β) : UpdateItem α → m (UpdateItem β)
  | .element item => do return .element (← read item)
  | .sequence kind items => do return .sequence kind (← items.mapM read)

def UpdateSequence.mapM {m : Type → Type} [Monad m] {α β : Type}
    (read : α → m β) (value : UpdateSequence α) : m (UpdateSequence β) := do
  return ⟨value.kind, ← value.items.mapM (UpdateItem.mapM read)⟩

/-- Read every operand in display order before checking its represented atom
profile. Pair shape and length are checked during update, after preparation. -/
def UpdateSequence.prepare {Item Value Failure : Type} (read : Item → Except Failure Value)
    (atom? : Value → Option Atom) (unsupported : Failure)
    (value : UpdateSequence Item) : Except Failure (UpdateSequence Atom) := do
  let reached ← value.mapM read
  (reached.mapM atom?).elim (.error unsupported) .ok

def clearAttribute : String := "clear"

def getItemAttribute : String := "__getitem__"

inductive Method where
  | clear
  | get
  | getItem
  | contains
  | update
  | keys
  | values
  | items
  deriving DecidableEq, Repr

def method? (field : String) : Option Method :=
  if field == clearAttribute then some .clear
  else if field == "get" then some .get
  else if field == getItemAttribute then some .getItem
  else if field == "__contains__" then some .contains
  else if field == "update" then some .update
  else if field == "keys" then some .keys
  else if field == "values" then some .values
  else if field == "items" then some .items
  else none

structure Clear where
  receiver : String
  arguments : List Argument

structure Get where
  receiver : String
  key : Argument
  fallback : Argument

inductive ReadValue where
  | atom (value : Atom)
  | object (value : Object)
  | unsupported

inductive Failure where
  | missingName (name : String)
  | clearArity (actual : Nat)
  | unsupported

def readName (globals : String → Option ReadValue) (name : String) :
    Except Failure ReadValue :=
  (globals name).elim (.error (.missingName name)) .ok

def Argument.read (globals : String → Option ReadValue) : Argument → Except Failure ReadValue
  | .literal value => .ok (.atom value)
  | .global name => readName globals name

/-- Resolve the stock method before preparing arguments. Positional arguments
are read in order even when their count will fail the stock arity check. -/
def Clear.prepare (call : Clear) (globals : String → Option ReadValue)
    (resolve : Object → Option (List Entry)) : Except Failure Object := do
  let .object object ← readName globals call.receiver | throw .unsupported
  let some _ := resolve object | throw .unsupported
  let arguments ← call.arguments.mapM (Argument.read globals)
  match arguments with
  | [] => return object
  | _ :: _ => throw (.clearArity arguments.length)

/-- The live receiver selects the stock method before argument preparation.
Even on a hit the default is read before lookup. The object table validates
the handle and supplies the contents used by the lookup. -/
def Get.eval (test : Get) (globals : String → Option ReadValue) (resolve : Object → Option (List Entry)) :
    Except Failure Atom := do
  let .object object ← readName globals test.receiver | throw .unsupported
  let some entries := resolve object | throw .unsupported
  let key ← test.key.read globals
  let fallback ← test.fallback.read globals
  let .atom needle := key | throw .unsupported
  let .atom defaultValue := fallback | throw .unsupported
  return Core.Module.dictionaryGet TupleDispatch.Element.equal entries needle defaultValue

end Silmaril.Languages.Python.Core.Module.Dictionary
