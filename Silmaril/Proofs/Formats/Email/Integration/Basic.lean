module

public import Silmaril.Formats.Email.Integration.Defs

public section

namespace Silmaril.Proofs.Formats.Email.Integration

open Silmaril.Formats.Email Silmaril.Formats.Email.Integration
open Silmaril.Formats.Email.Dasl

variable {Tree Route Tx Id AccountId Name Flags α : Type}

theorem verified_node {read : BlockReader} {key : NodeCid} {b : ByteArray} :
    verified read key.val = some b ↔
      read key.val = some b ∧ WithinSha256Limit b ∧ NodeCid.ofBlock b = key := by
  have codec : key.val.val[1]? = some 0x71 := key.property
  simp [verified, codec, Option.filter_eq_some_iff, Subtype.ext_iff]

theorem canonical_iff {b : ByteArray} {obj : Object} :
    canonicalObject? b = some obj ↔ obj.encode? = some b := by
  constructor
  · simp [canonicalObject?, Option.bind_eq_some_iff, guard]
  · intro h
    simp [canonicalObject?, Object.wire_roundtrip h, h]

theorem object_iff {read : BlockReader} {key : NodeCid} {obj : Object} :
    objectAt? read key = some obj ↔
      ∃ b, read key.val = some b ∧ WithinSha256Limit b ∧ NodeCid.ofBlock b = key ∧
        obj.encode? = some b := by
  simp only [objectAt?, Option.bind_eq_some_iff, verified_node, canonical_iff, and_assoc]

variable (s : Snapshot Tree Route Tx Id AccountId Name Flags)

theorem raw_message_iff {key : RawCid} {m : Mail} :
    s.index.message? (.raw key) = some m ↔
      ∃ b, (Object.bare key).ExactSource (rawReader s.read) b ∧ s.hook.parses b m := by
  have codec : key.val.val[1]? = some 0x55 := key.property
  simp [CAS.Index.message?, CAS.ContentStore.message?_raw, Snapshot.index, content,
    CAS.ContentStore.ofReader, verified, codec, Object.ExactSource, Object.raw?,
    ImfHook.parses, Option.bind_eq_some_iff]

theorem faithful_iff {both : WithRaw} :
    both.Faithful (rawReader s.read) s.hook.parses ↔
      ∃ m, s.index.message? (.raw both.raw) = some m ∧
        Parsed.project both.parsed.metadata.detail both.parsed.bodyPolicy m = both.parsed := by
  simp only [WithRaw.Faithful, Object.ExactSource, Object.raw?, Option.bind_some, Parsed.FaithfulTo,
    raw_message_iff]
  constructor
  · rintro ⟨b, resolved, m, parsed, view⟩
    exact ⟨m, ⟨b, resolved, parsed⟩, view⟩
  · rintro ⟨m, ⟨b, resolved, parsed⟩, view⟩
    exact ⟨b, resolved, m, parsed, view⟩

theorem object_message (key : NodeCid) :
    s.index.message? (.semantic key) = (objectAt? s.read key).bind (objectMail? s.read s.hook) := by
  simp [CAS.Index.message?, CAS.ContentStore.message?_parsed, Snapshot.index, content,
    CAS.ContentStore.ofReader, objectAt?, Option.bind_assoc]

theorem message_of_faithfulTo {key : NodeCid} {obj : Object} {p : Parsed} {b : ByteArray}
    (found : objectAt? s.read key = some obj) (view : obj.parsed? = some p)
    (faithful : p.FaithfulTo s.hook.parses b) :
    s.index.message? (.semantic key) =
      (s.hook.mail? b).map (fun m => storedMail (Parsed.project p.metadata.detail p.bodyPolicy m)) := by
  obtain ⟨m, accepted, same⟩ := faithful
  change s.hook.mail? b = some m at accepted
  rw [object_message, found, accepted, Option.map_some, same]
  cases obj <;> simp_all [Object.parsed?, objectMail?]

theorem sender_consistency {key : NodeCid} {both : WithRaw}
    (found : objectAt? s.read key = some (.parsedRaw both))
    (faithful : both.Faithful (rawReader s.read) s.hook.parses) (field : CAS.SenderField) :
    s.index.senderRows (.semantic key) (.header field) =
      if both.parsed.metadata.detail = .core ∧ field = .sender then []
      else s.index.senderRows (.raw both.raw) (.header field) := by
  obtain ⟨m, raw, same⟩ := (faithful_iff s).mp faithful
  have fields (d : Detail) (p : BodyPolicy) :
      field.addresses (storedMail (Parsed.project d p m)) =
        if d = .core ∧ field = .sender then [] else field.addresses m := by
    cases d <;> cases field <;> rfl
  simp only [CAS.Index.senderRows, object_message, found, Option.bind_some, objectMail?,
    raw, Option.toList_some, List.flatMap_singleton]
  rw [← same, fields, same]
  split <;> rfl

theorem recipient_consistency {key : NodeCid} {both : WithRaw}
    (found : objectAt? s.read key = some (.parsedRaw both))
    (faithful : both.Faithful (rawReader s.read) s.hook.parses) (field : CAS.RecipientField) :
    s.index.recipientRows (.semantic key) (.header field) =
      if both.parsed.metadata.detail = .core then []
      else s.index.recipientRows (.raw both.raw) (.header field) := by
  obtain ⟨m, raw, same⟩ := (faithful_iff s).mp faithful
  have fields (d : Detail) (p : BodyPolicy) :
      field.addresses (storedMail (Parsed.project d p m)) =
        if d = .core then [] else field.addresses m := by
    cases d <;> rfl
  simp only [CAS.Index.recipientRows, object_message, found, Option.bind_some, objectMail?,
    raw, Option.toList_some, List.flatMap_singleton]
  rw [← same, fields, same]
  split <;> rfl

theorem rowsFor_eq_nil_iff {Addr Id : Type} (ids : Addr → List Id) (addresses : List Addr) :
    CAS.rowsFor ids addresses = [] ↔ addresses = [] := by
  cases addresses with
  | nil => simp [CAS.rowsFor]
  | cons a rest =>
    cases h : ids a <;> simp [CAS.rowsFor, CAS.candidates, h]

end Silmaril.Proofs.Formats.Email.Integration
