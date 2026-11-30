module

public import Silmaril.Formats.Dasl.Encode.Thms
public import Silmaril.Semantics.CallComponent.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.CallComponent

open Silmaril.Semantics.CallComponent

/-- Provisional string identifiers. The graph reference binds the document to
the graph identifier supplied by the caller of the checker. -/
structure Document where
  graphId : String
  componentId : String
  parentId : Option String
  component : Component String String

namespace Codec

def optionalText : Encode.TotalCodec (Option String) Value where
  encode
    | none => .null
    | some text => .string text
  decode?
    | .null => some none
    | .string text => some (some text)
    | _ => none
  recovers value := by cases value <;> rfl

def entryFields : Encode.TotalCodec (Entry String String) (List Value) where
  encode entry :=
    [ .string entry.name, .string entry.target,
      optionalText.encode (entry.fromSite.map Prod.fst),
      optionalText.encode (entry.fromSite.map Prod.snd) ]
  decode?
    | [.string name, .string target, .null, .null] =>
        some ⟨name, target, none⟩
    | [.string name, .string target, .string caller, .string site] =>
        some ⟨name, target, some (caller, site)⟩
    | _ => none
  recovers
    | ⟨_, _, none⟩ => rfl
    | ⟨_, _, some (_, _)⟩ => rfl

def importFields : Encode.TotalCodec (Import String String) (List Value) where
  encode port :=
    [.string port.name, .string port.fromSite.1, .string port.fromSite.2,
      optionalText.encode port.target]
  decode?
    | [.string name, .string caller, .string site, target] => do
        pure ⟨name, (caller, site), ← optionalText.decode? target⟩
    | _ => none
  recovers := by
    rintro ⟨name, ⟨caller, site⟩, target⟩
    cases target <;> rfl

def membersCodec : Encode.TotalCodec (List String) Value := Encode.listOf Encode.text

def entriesCodec : Encode.TotalCodec (List (Entry String String)) Value :=
  Encode.listOf (entryFields.then Encode.list)

def importsCodec : Encode.TotalCodec (List (Import String String)) Value :=
  Encode.listOf (importFields.then Encode.list)

def documentFields : Encode.TotalCodec Document (List Value) where
  encode d :=
    [ .string d.graphId, .string d.componentId, optionalText.encode d.parentId,
      membersCodec.encode d.component.members, entriesCodec.encode d.component.entries,
      importsCodec.encode d.component.imports ]
  decode?
    | [.string graph, .string id, parent, members, entries, imports] => do
        pure ⟨graph, id, ← optionalText.decode? parent,
          ⟨← membersCodec.decode? members, ← entriesCodec.decode? entries, ← importsCodec.decode? imports⟩⟩
    | _ => none
  recovers := by
    rintro ⟨graph, id, parent, ⟨members, entries, imports⟩⟩
    simp only [optionalText.recovers, membersCodec.recovers, entriesCodec.recovers,
      importsCodec.recovers, Option.pure_def]
    rfl

def tagged : Encode.TotalCodec Value (List Value) where
  encode body := [.string "silmaril/call-component/v1", body]
  decode?
    | [.string "silmaril/call-component/v1", body] => some body
    | _ => none
  recovers _ := rfl

end Codec

open Codec in
/-- Round-trip codec at the DASL value layer. Optional slots use DASL null. -/
def codec : Encode.TotalCodec Document Value :=
  (documentFields.then Encode.list).then (tagged.then Encode.list)

/-- Decode and check the graph reference, graph inventory and component cut. -/
def readChecked (expectedGraphId : String) (g : Graph String String String) (value : Value) :
    Option Document := do
  let d ← codec.decode? value
  if d.graphId = expectedGraphId ∧ g.Valid ∧ d.component.Valid g then some d else none

end Silmaril.Formats.Dasl.CallComponent
