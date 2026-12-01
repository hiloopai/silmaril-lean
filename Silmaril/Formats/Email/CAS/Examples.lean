module

public import Silmaril.Formats.Email.CAS.Thms
public import Silmaril.Crypto.SHA256
public import Silmaril.Formats.Cbor.Drisl.Thms
import Silmaril.Formats.Dasl.Wire.Thms

/-! # A retained sender's copy, two submissions and one mailbox placement -/

@[expose] public section

namespace Silmaril.Formats.Email.CAS.Examples

open Schema

abbrev Mail := Message String String String Unit

def date := "Thu, 1 Jan 1970 00:00:00 +0000"

def mail : Mail where
  core := ⟨["ann@example.org", "ben@example.org"], date, "Agenda"⟩
  headers := some {
    sender := some "editor@example.org"
    destinations := {
      «to» := ["team@example.org"], cc := ["copy@example.org"], bcc := some ["blind@example.org"] }
    extra := () }

def rawBytes : ByteArray :=
  ("From: ann@example.org, ben@example.org\r\nSender: editor@example.org\r\nDate: " ++ date ++
   "\r\nTo: team@example.org\r\nCc: copy@example.org\r\nBcc: blind@example.org\r\n\r\nAgenda").toUTF8

/-- This fixture's object layout is an array of authors, date, body, sender,
To, Cc and Bcc. The example decoder recognizes this one block. -/
def objectBytes : ByteArray :=
  let textValue (s : String) : Cbor.Value := .text s.toUTF8.data.toList
  ⟨(Cbor.Value.array [
    .array (mail.core.authors.map textValue), textValue date, textValue mail.core.body,
    textValue "editor@example.org", .array [textValue "team@example.org"],
    .array [textValue "copy@example.org"], .array [textValue "blind@example.org"]]).encode.toArray⟩

def sha256Cid (bytes : ByteArray) (codec : UInt8) (allowed : codec = 0x55 ∨ codec = 0x71) :
    Dasl.Wire.Cid :=
  let digest := Crypto.SHA256.digest bytes.data.toList
  ⟨1 :: codec :: 0x12 :: 32 :: digest, Cbor.Drisl.cidOk_dasl_exact_iff.mpr
    ⟨codec, digest, rfl, allowed, Crypto.SHA256.digest_length _⟩⟩

def rawCid : RawCid := ⟨sha256Cid rawBytes 0x55 (.inl rfl), rfl⟩
def parsedCid : ParsedCid := ⟨sha256Cid objectBytes 0x71 (.inr rfl), rfl⟩

abbrev rawKey : ContentKey := .raw rawCid
abbrev parsedKey : ContentKey := .semantic parsedCid

def readBlock (cid : Dasl.Wire.Cid) : Option ByteArray :=
  if cid = rawCid.val then some rawBytes
  else if cid = parsedCid.val then some objectBytes else none

def content : ContentStore Mail :=
  .ofReader readBlock (fun bytes => if bytes = objectBytes then some mail else none)

inductive Attempt where
  | initial | retry
  deriving DecidableEq

def envelope : Attempt → Envelope String
  | .initial => ⟨some "bounces@example.org", ["member@example.org", "copy@example.org", "member@example.org"]⟩
  | .retry => ⟨none, ["other@example.org"]⟩

/-- Application account IDs. The two possible owners of "team" are retained.
The route directory can disagree with the header directory on the same text. -/
def index : Index String String String String Unit Attempt Nat where
  content := content
  parseRaw bytes := if bytes = rawBytes then some mail else none
  submission tx := some ⟨rawKey, envelope tx⟩
  headerIds
    | "ann@example.org" => [1]
    | "ben@example.org" => [2]
    | "editor@example.org" => [3]
    | "team@example.org" => [4, 5]
    | "blind@example.org" => [6]
    | _ => []
  routeIds
    | "member@example.org" => [7]
    | "copy@example.org" => [8]
    | _ => []

/-- The mailbox schema accepts the same typed key as the side tables. -/
def placement : Placement ContentKey (List (Schema.Flag String)) := ⟨⟨7, by decide⟩, rawKey, [.seen]⟩

theorem raw_lookup : index.content.lookup placement.message = some (.inl rawBytes) := by
  simp [placement, index, ContentStore.lookup, content, ContentStore.ofReader, readBlock]

theorem parsed_lookup : index.content.lookup parsedKey = some (.inr mail) := by
  have distinct : parsedCid.val ≠ rawCid.val := fun h =>
    Dasl.Wire.object_raw_disjoint (h ▸ parsedCid.property) rawCid.property
  simp [index, ContentStore.lookup, content, ContentStore.ofReader, readBlock, distinct]

theorem raw_message : index.message? rawKey = some mail := by
  have hit : index.content.lookup rawKey = _ := raw_lookup
  simp only [Index.message?, ContentStore.message?, hit]
  simp [index]

theorem parsed_message : index.message? parsedKey = some mail := by
  simp [Index.message?, ContentStore.message?, parsed_lookup]

theorem envelope_lookup (tx : Attempt) : index.envelope? placement.message tx = some (envelope tx) :=
  (index.envelope?_eq_some_iff _ _ _).2 ⟨⟨_, raw_lookup⟩, rfl⟩

theorem parsed_key_has_no_submission (tx : Attempt) : index.envelope? parsedKey tx = none := by
  simp only [Index.envelope?, parsed_lookup]
  simp [index, rawKey, parsedKey]

theorem multiple_senders :
    index.senderRows rawKey (.header .fromAuthors) = [⟨"ann@example.org", some 1⟩, ⟨"ben@example.org", some 2⟩] ∧
    index.senderRows rawKey (.header .sender) = [⟨"editor@example.org", some 3⟩] := by
  simp only [Index.senderRows, raw_message]
  decide

theorem reverse_paths :
    index.senderRows placement.message (.envelope .initial) = [⟨"bounces@example.org", none⟩] ∧
    index.senderRows placement.message (.envelope .retry) = [] := by
  simp only [Index.senderRows, envelope_lookup]
  decide

theorem recipients_by_submission :
    index.recipientRows placement.message (.envelope .initial) =
      [⟨"member@example.org", some 7⟩, ⟨"copy@example.org", some 8⟩, ⟨"member@example.org", some 7⟩] ∧
    index.recipientRows placement.message (.envelope .retry) = [⟨"other@example.org", none⟩] := by
  simp only [Index.recipientRows, envelope_lookup]
  decide

theorem retained_copy_recipients :
    index.displayRecipients rawKey =
      [⟨"team@example.org", some 4⟩, ⟨"team@example.org", some 5⟩, ⟨"copy@example.org", none⟩] ∧
    index.recipientRows rawKey (.header .bcc) = [⟨"blind@example.org", some 6⟩] := by
  simp only [Index.displayRecipients, Index.recipientRows, raw_message]
  decide

end Silmaril.Formats.Email.CAS.Examples
