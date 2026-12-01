module

public import Silmaril.Formats.Email.Eml.Plain
public import Silmaril.Formats.Email.Eml.Display
public import Silmaril.Formats.Email.Integration.Thms

/-! # Project the checked plain subset into the mailbox store -/

@[expose] public section

namespace Silmaril.Formats.Email.Eml

open IMF IMF.FieldValues Mime

def addresses (r : Message.Reading) (t : Message.Tag) : Option (List String) := do
  let fields := r.layout.headers.filter (·.tag == t)
  let xs := fields.flatMap fun h => (h.addresses?.getD []).flatMap Message.Address.mailboxes
  xs.mapM fun x => String.fromUTF8? x.toByteArray

def utcSecond? (h : Message.Header) : Option Int64 := do
  let d ← (match h.raw.tag.rule, h.witness with
    | .date, d => d.interpret?
    | _, _ => none)
  let z ← d.nominalUtcSecond?
  if bound : Int64.minValue.toInt ≤ z ∧ z ≤ Int64.maxValue.toInt then
    return Int64.ofIntLE z bound.1 bound.2
  else none

def displayString? (xs : List EncodedWord.Display) : Option String := do
  let ss ← xs.mapM fun
    | .text s => some s
    | .source b => String.fromUTF8? b.toByteArray
  return String.join ss

/-- From an accepted plain tree. Preserve body CRLF and header address
order. The DASL object chooses its own body policy after this projection. -/
def project? (r : Message.Reading) : Option Dasl.Mail := do
  let .current [] hs := r.layout | none
  guard (hs.all (Plain.supportedTag ·.tag) && Message.cardinality hs .date .from_ .sender)
  let findField := fun t => hs.find? (·.tag == t)
  let stamp ← utcSecond? (← findField .date)
  let authors ← addresses r .from_
  let subject ← (findField .subject).mapM fun h => do displayString? (← Display.headerText? h)
  let blind ← (findField .bcc).mapM fun _ => addresses r .bcc
  return {
    core := ⟨authors, stamp, ← String.fromUTF8? (r.body.getD []).toByteArray⟩
    headers := some {
      destinations := ⟨← addresses r .to, ← addresses r .cc, blind⟩
      sender := (← addresses r .sender).head?
      replyTo := ← addresses r .replyTo
      subject
      extra := () } }

def hook : Integration.ImfHook Message.Reading := ⟨Plain.parse?, project?⟩

end Silmaril.Formats.Email.Eml
