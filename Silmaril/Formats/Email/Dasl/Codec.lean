module

public import Silmaril.Formats.Email.Dasl.Defs
public import Silmaril.Formats.Dasl.Encode.Thms
public import Silmaril.Formats.Dasl.Wire.Canonical.Defs

/-! # Version 1 DASL layouts

Fixed-arity lists use the repository's ordered list codec. Optional values use
zero or one list entry, including for optional lists such as Bcc. -/

@[expose] public section

namespace Silmaril.Formats.Email.Dasl

open Silmaril.Formats.Dasl

abbrev Node := Shallow Wire.Cid
abbrev Codec (α : Type) := Encode.TotalCodec α Node

namespace Shape

def raw : Codec RawCid where
  encode key := .ref (.blob key.val)
  decode?
    | .ref (.blob cid) =>
      if h : cid.val[1]? = some 0x55 then some ⟨cid, h⟩ else none
    | _ => none
  recovers key := by
    have valid : key.val.val[1]? = some 0x55 := key.property
    simp [valid]

abbrev texts : Codec (List String) := Encode.listOf Encode.text

def optional {α : Type} (item : Codec α) : Codec (Option α) where
  encode
    | none => Encode.list.encode []
    | some a => Encode.list.encode [item.encode a]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [] => pure none
    | [x] => pure (some (← item.decode? x))
    | _ => none
  recovers x := by cases x <;> simp [Encode.TotalCodec.recovers]

def core : Codec Core where
  encode c := Encode.list.encode [texts.encode c.authors, Encode.signed.encode c.date, .string c.body]
  decode? tree := do
    let [authors, date, .string body] ← Encode.list.decode? tree | none
    return ⟨← texts.decode? authors, ← Encode.signed.decode? date, body⟩
  recovers c := by cases c; simp [Encode.TotalCodec.recovers]

def headers : Codec Headers where
  encode h := Encode.list.encode [
    texts.encode h.destinations.to, texts.encode h.destinations.cc,
    (optional texts).encode h.destinations.bcc, (optional Encode.text).encode h.sender,
    texts.encode h.replyTo, (optional Encode.text).encode h.subject,
    (optional Encode.text).encode h.messageId]
  decode? tree := do
    let [recipients, cc, bcc, sender, reply, subject, id] ← Encode.list.decode? tree | none
    return ⟨⟨← texts.decode? recipients, ← texts.decode? cc, ← (optional texts).decode? bcc⟩,
      ← (optional Encode.text).decode? sender, ← texts.decode? reply,
      ← (optional Encode.text).decode? subject, ← (optional Encode.text).decode? id, ()⟩
  recovers h := by rcases h with ⟨⟨_, _, _⟩, _, _, _, _, ⟨⟩⟩; simp [Encode.TotalCodec.recovers]

def metadata : Codec Metadata where
  encode
    | .core c => Encode.list.encode [.string "core", core.encode c]
    | .structured m => Encode.list.encode
        [.string "structured", core.encode m.core, (optional headers).encode m.headers]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string "core", c] => return .core (← core.decode? c)
    | [.string "structured", c, h] => return .structured ⟨← core.decode? c, ← (optional headers).decode? h⟩
    | _ => none
  recovers m := by cases m <;> simp [Encode.TotalCodec.recovers]

def policy : Codec BodyPolicy where
  encode
    | .preserve => .string "preserve"
    | .lf => .string "lf"
  decode?
    | .string "preserve" => some .preserve
    | .string "lf" => some .lf
    | _ => none
  recovers p := by cases p <;> rfl

def parsed : Codec Parsed where
  encode p := Encode.list.encode [.string "silmaril/email/v1", policy.encode p.bodyPolicy, metadata.encode p.metadata]
  decode? tree := do
    let [.string "silmaril/email/v1", b, fields] ← Encode.list.decode? tree | none
    return ⟨← policy.decode? b, ← metadata.decode? fields⟩
  recovers p := by cases p; simp [Encode.TotalCodec.recovers]

def paired : Codec WithRaw where
  encode p := Encode.list.encode [.string "silmaril/email+raw/v1", parsed.encode p.parsed, raw.encode p.raw]
  decode? tree := do
    let [.string "silmaril/email+raw/v1", view, ref] ← Encode.list.decode? tree | none
    return ⟨← parsed.decode? view, ← raw.decode? ref⟩
  recovers p := by cases p; simp [Encode.TotalCodec.recovers]

end Shape

def Object.toNode : Object → Node
  | .bare key => Shape.raw.encode key
  | .parsed view => Shape.parsed.encode view
  | .parsedRaw both => Shape.paired.encode both

def Object.fromNode? (node : Node) : Option Object :=
  match node with
  | .ref _ => (Shape.raw.decode? node).map .bare
  | .list 3 fields =>
    match fields 0 with
    | .string "silmaril/email/v1" => (Shape.parsed.decode? node).map .parsed
    | .string "silmaril/email+raw/v1" => (Shape.paired.decode? node).map .parsedRaw
    | _ => none
  | _ => none

def Object.encode? (obj : Object) : Option ByteArray := Wire.renderBounded? obj.toNode

def Object.decode? (block : ByteArray) : Option Object := (Wire.parse? block).bind fromNode?

/-- Hash the emitted canonical node block in the object codec domain. -/
def Object.cid? (obj : Object) : Option NodeCid := do
  let block ← obj.encode?
  guard (block.size < 2 ^ 61)
  return NodeCid.ofBlock block

end Silmaril.Formats.Email.Dasl
