module

public import Silmaril.Formats.Cbor.Drisl.Model.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.Masl

open Silmaril.Formats
open Silmaril.Formats.Cbor.Drisl

/-! MASL 2026-11-20, the stabilising specification at https://dasl.ing/masl.html.
The model deliberately retains arbitrary fields in the existing ordered DRISL
tree. Validation only interprets the exact, case-sensitive names reserved by
MASL, so applications can add namespaced metadata without losing it. -/

abbrev Cid := Cbor.Drisl.Cid .any
abbrev Scalar := Cbor.Drisl.Scalar Cbor.Drisl.Number Cid
abbrev Value := Cbor.Drisl.Ordered Cid

structure Resource where
  path : String
  src : Cid
  metadata : Value

inductive Mode where
  | single
  | bundle
  | neither
  deriving DecidableEq, Repr

structure Model where
  value : Value
  mode : Mode
  src : Option Cid
  resources : List Resource

def objectEntries : Value → Option (List (String × Value))
  | .map entries => some entries.toEntries
  | _ => none

def wellFormed? : {index : JsonIx} → RawSyn String Scalar index → Bool
  | _, .scalar _ => true
  | _, .list values => wellFormed? values
  | _, .map entries => decide entries.keys.Nodup && wellFormed? entries
  | _, .nil => true
  | _, .cons head tail => wellFormed? head && wellFormed? tail
  | _, .objNil => true
  | _, .objCons _ value tail => wellFormed? value && wellFormed? tail

def member (entries : List (String × Value)) (name : String) : Option Value :=
  match entries.filter (fun entry => entry.1 == name) with
  | [(_, value)] => some value
  | _ => none

def scalar : Value → Option Scalar
  | .scalar value => some value
  | _ => none

def link? : Value → Option Cid
  | .scalar (.link cid) => some cid
  | _ => none

def string? : Value → Option String
  | .scalar (.data (.string value)) => some value
  | _ => none

def integer? : Value → Option Integer
  | .scalar (.data (.number (.integer value))) => some value
  | _ => none

def isOne : Value → Bool
  | .scalar (.data (.number (.integer (.uint value)))) => value == 1
  | _ => false

def arrayValues : Value → Option (List Value)
  | .list values => some values.toList
  | _ => none

def allLinks : Value → Bool
  | .list values => values.toList.all (link? · |>.isSome)
  | _ => false

def path (value : String) : Bool := "/".toList.isPrefixOf value.toList

def resourceEntry (entry : String × Value) : Option Resource := do
  let metadata := entry.2
  let fields ← objectEntries metadata
  let src ← member fields "src"
  let cid ← link? src
  pure ⟨entry.1, cid, metadata⟩

def resourceEntries (value : Value) : Option (List Resource) := do
  let entries ← objectEntries value
  if entries.all (fun entry => path entry.1) then
    entries.mapM resourceEntry
  else none

def resourcePaths (resources : List Resource) : List String := resources.map Resource.path

def crossResourceHeaders (resources : List Resource) : Bool :=
  resources.all fun resource =>
    let fields := (objectEntries resource.metadata).getD []
    let check (name : String) : Bool :=
      match member fields name with
      | none => true
      | some value =>
          match string? value with
          | some target => target != resource.path && (resourcePaths resources).contains target
          | none => false
    check "sourcemap" && check "speculation-rules"

def validateEntries (entries : List (String × Value)) : Bool :=
  let resources? := member entries "resources"
  let resources := resources?.bind resourceEntries
  let srcOK := match resources? with
    | some _ => true
    | none => match member entries "src" with
      | none => true
      | some value => (link? value).isSome
  let prevOK := match member entries "prev" with
    | none => true
    | some value => (link? value).isSome
  let typeOK := match member entries "$type" with
    | none => true
    | some value => string? value == some "ing.dasl.masl"
  let carOK := match member entries "version" with
    | none => true
    | some value => isOne value
  let rootsOK := match member entries "roots" with
    | none => true
    | some value => allLinks value
  let modeOK := match resources with
    | none => resources?.isNone
    | some rs => rs.all (fun r => (objectEntries r.metadata).isSome) && crossResourceHeaders rs
  srcOK && prevOK && typeOK && carOK && rootsOK && modeOK

def validate (value : Value) : Bool :=
  if wellFormed? value then
    match objectEntries value with
    | some entries => validateEntries entries
    | none => false
  else false

def classify (value : Value) : Option Mode :=
  match objectEntries value with
  | none => none
  | some entries =>
      let src := (member entries "src").isSome
      let resources := (member entries "resources").isSome
      if resources then some .bundle else if src then some .single else some .neither

def model? (value : Value) : Option Model := do
  if !validate value then none else
    let entries ← objectEntries value
    let src := (member entries "src").bind link?
    let resources ← match member entries "resources" with
      | none => pure []
      | some value => resourceEntries value
    pure ⟨value, (classify value).getD .neither, src, resources⟩

def parse? (bytes : List UInt8) : Option Model := do
  let value ← parseCbor? drislCbor (Cid.codec .any) bytes
  model? value

def render? (model : Model) : Option (List UInt8) :=
  if validate model.value then renderCbor? drislCbor (Cid.codec .any) model.value else none

end Silmaril.Formats.Dasl.Masl
