module

public import Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector.Defs

/-! # Reached preparation of exact dictionary call spreads -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.KeywordSpread

open Call.KeywordSpread (Group Keywords Mapping merge diagnosticAtom?)
open Call.FixedKeywordCollector (Actuals)
open Core.Module.Dictionary (Atom Argument)

/-- This binder's identifiers are Lean strings; exact Python strings with
surrogates are not silently converted to different keyword names. -/
def strictString? (value : Core.Text) : Option String :=
  value.utf8Bytes?.bind fun bytes => String.fromUTF8? ⟨bytes.toArray⟩

def definitionPrefix (value : Option Value) : Option String := do
  match value with
  | none | some .none => return ""
  | some value =>
    let atom ← value.tupleElement?
    let moduleName ← (diagnosticAtom? atom).bind strictString?
    return if moduleName == "builtins" then "" else moduleName ++ "."

def recordOwner (heap : Heap) (code : CodeRef) (qualifier : Option String) : Heap :=
  { heap with keywordOwners := (code, qualifier) :: heap.keywordOwners }

def typeError (message : String) : Failure := .defined (Class.typeError message)

/-- Only exact values whose type cannot supply a mapping protocol. -/
def nonMappingType? (heap : Heap) : Value → Option String
  | .int _ => some "int"
  | .bool _ => some "bool"
  | .float64 _ => some "float"
  | .text _ => some "str"
  | .bytes _ => some "bytes"
  | .none => some "NoneType"
  | .tuple _ => some "tuple"
  | value@(.flatList _) => Class.valueTypeName heap value
  | _ => none

def readMapping (read : String → Except Failure Value) (mapping : Mapping) : EStateM Failure Heap Value :=
  fun heap => match mapping with
  | .operand operand => withHeap heap (KeywordCollector.readArgument read operand)
  | .display items =>
    let evaluated := items.mapM fun (key, value) => do
      let key ← KeywordCollector.readArgument read key
      let value ← KeywordCollector.readArgument read value
      return (key, value)
    match evaluated with
    | .error error => .error error heap
    | .ok pairs =>
      match pairs.mapM (fun (k, v) => Prod.mk <$> k.tupleElement? <*> v.tupleElement?) with
      | none => .error .unsupportedDictionaryOperand heap
      | some entries =>
        let (object, reached) := heap.materializeDictionary entries
        .ok (.dictionary object) reached

def mergeAt (qualified : Option String) (existing incoming : Keywords) : Except Failure Keywords :=
  match merge existing incoming with
  | .ok reached => .ok reached
  | .error key => do
    let some name := qualified | throw .unsupportedPreparedCall
    let some shown := (diagnosticAtom? key).bind strictString? | throw .unsupportedPreparedCall
    throw (typeError s!"{name}() got multiple values for keyword argument '{shown}'")

def readGroup (read : String → Except Failure Value) (qualified : Option String) (existing : Keywords) :
    Group → EStateM Failure Heap Keywords
  | .explicit items => fun heap => withHeap heap do
    let values ← KeywordCollector.readInputs read items
    mergeAt qualified existing (values.map fun (name, value) => (Class.Prepared.key name, value))
  | .spread mapping => do
    let value ← readMapping read mapping
    fun heap => withHeap heap do
      match value with
      | .dictionary reference =>
        let some entries := heap.dictionaryEntries? reference | throw .unsupportedDictionaryOperand
        mergeAt qualified existing (entries.map fun (key, value) => (key, Value.ofTupleElement value))
      | _ =>
        let some kind := nonMappingType? heap value | throw .unsupportedPreparedCall
        let some name := qualified | throw .unsupportedPreparedCall
        throw (typeError s!"{name}() argument after ** must be a mapping, not {kind}")

def finish (positionals : List Value) (keywords : Keywords) : Except Failure Actuals := do
  let some texts := keywords.mapM (fun | (.text key, value) => some (key, value) | _ => none) |
    throw (typeError "keywords must be strings")
  let some named := texts.mapM (fun (name, value) => (strictString? name).map (·, value)) |
    throw .unsupportedPreparedCall
  return ⟨positionals, named⟩

/-- Private merge state never stands for a Python object. Only explicit
source displays allocate here; the binder, if reached, allocates kwargs. -/
def prepare (read : String → Except Failure Value) (qualified : Option String) (inputs : Call.KeywordSpread.Inputs) :
    EStateM Failure Heap Actuals := do
  let values ← fun heap => withHeap heap (inputs.positionals.mapM (KeywordCollector.readArgument read))
  let keywords ← inputs.groups.foldlM (readGroup read qualified) []
  fun heap => withHeap heap (finish values keywords)

end Silmaril.Languages.Python.Core.Closure.Executor.KeywordSpread
