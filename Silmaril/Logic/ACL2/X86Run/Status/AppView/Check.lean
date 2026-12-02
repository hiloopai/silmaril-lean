module

public import Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Source
public import Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Source
public import Silmaril.Logic.ACL2.Standard.Pure.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.AppView

open Standard Translated

def primitives : RecordPrimitives := recordPrimitives fieldRules Tlb.recordFields

def elemDefault (field : Object) : Object := (fieldRule fieldRules field).fallback

def elemP (field value : Object) : Object :=
  .ofBool ((fieldRule fieldRules field).fieldType.accepts Tlb.recordFields value)

def get1 (key entries : Object) : Object := readEntries primitives key (elemDefault key.car) entries

abbrev Operation := Σ arity : Nat, (Fin arity → Object) → Object

def unary (name : Name) (f : Object → Object) : Name × Operation :=
  (name, ⟨1, fun args => f (args 0)⟩)

def binary (name : Name) (f : Object → Object → Object) : Name × Operation :=
  (name, ⟨2, fun args => f (args 0) (args 1)⟩)

/-- The finite reader signature has concrete operations at every entry.
The recursive calls reuse the structurally recursive record definitions. -/
def operations : List (Name × Operation) :=
  [unary appViewName appView,
   unary Source.appViewAName appView,
   unary BooleanReaders.enablePeripheralsName BooleanReaders.enablePeripherals,
   unary BooleanReaders.Source.enablePeripheralsAName BooleanReaders.enablePeripherals,
   unary BooleanReaders.handleExceptionsName BooleanReaders.handleExceptions,
   unary BooleanReaders.Source.handleExceptionsAName BooleanReaders.handleExceptions,
   unary BooleanReaders.inhibitInterruptsName BooleanReaders.inhibitInterrupts,
   unary BooleanReaders.Source.inhibitInterruptsAName BooleanReaders.inhibitInterrupts,
   (BooleanReaders.Source.setEntriesName, ⟨3, fun args =>
     setEntries primitives (args 0) (elemDefault (args 0).car) (args 1) (args 2)⟩),
   (Source.xrName, ⟨3, fun args => persistentRead (args 0) (args 1) (args 2)⟩),
   binary Source.getName (fun key state => get1 key (toRecord primitives state).car),
   binary Source.get1Name get1,
   unary Source.toMtrName (toRecord primitives),
   unary Source.recPName (fun state => .ofBool (recordP primitives state)),
   unary Source.recP1Name (fun entries => .ofBool (entriesP fieldRules Tlb.recordFields entries)),
   unary Source.elemDefaultTopName (fun key => elemDefault key.car),
   binary Source.elemPTopName (fun key value => elemP key.car value),
   unary Source.boolFixName (fun value => .ofBool (decide (value ≠ .nil))),
   unary ⟨"X86ISA", "X86-ELEM-DEFAULT"⟩ elemDefault,
   binary ⟨"X86ISA", "X86-ELEM-P"⟩ elemP,
   unary Source.ttyBufferPName (fun x => .ofBool (ttyBufferP x)),
   unary ⟨"COMMON-LISP", "CAR"⟩ Object.car,
   unary ⟨"COMMON-LISP", "CDR"⟩ Object.cdr,
   unary ⟨"COMMON-LISP", "CONSP"⟩ (fun x => .ofBool x.consp),
   unary Source.endpName (fun x => .ofBool (!x.consp)),
   unary ⟨"COMMON-LISP", "ATOM"⟩ (fun x => .ofBool (!x.consp)),
   unary ⟨"COMMON-LISP", "NULL"⟩ Object.logicalNot,
   unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot,
   binary Source.beforeName (fun x y => .ofBool (ObjectOrder.before x y)),
   binary ⟨"ACL2", "LEXORDER"⟩ (fun x y => .ofBool (ObjectOrder.lexorder x y)),
   binary ⟨"ACL2", "UNSIGNED-BYTE-P"⟩ (fun w x => .ofBool (unsignedByteP w.natRank x))]

def operationIn (table : List (Name × Operation)) (name : Name) : Option Operation :=
  (table.find? fun entry => decide (entry.1 = name)).map Prod.snd

def signatureOf (table : List (Name × Operation)) : Signature :=
  ⟨fun name => (operationIn table name).map Sigma.fst⟩

def interpretationOf (table : List (Name × Operation)) : Interpretation (signatureOf table) :=
  fun {arity} f args =>
    match h : operationIn table f.val with
    | some selected =>
      have eq : selected.1 = arity := Option.some.inj (by simpa [signatureOf, h] using f.property)
      selected.2 (fun i => args (i.cast eq))
    | none => False.elim (by simpa [signatureOf, h] using f.property)

def operation := operationIn operations

def signature := signatureOf operations

def interpretation : Interpretation signature := interpretationOf operations

/-- A checked body preserves arity, quotations, and lexical argument positions. -/
def checked (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true) :
    Checked signature scope body :=
  (lower signature scope body).get h

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  (checked scope body h).eval interpretation args

end Silmaril.Logic.ACL2.X86Run.Status.AppView
