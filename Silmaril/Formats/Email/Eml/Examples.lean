module

import all Init.Data.List.SplitOn.Basic
import all Init.Data.String.Defs
import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year
public import Silmaril.Formats.Email
public import Silmaril.Formats.Email.Eml.MimeExamples
public import Silmaril.Formats.Email.Integration.Examples

/-! # Exact bytes, direct and encoded international text, and mailbox roles -/

@[expose] public section

namespace Silmaril.Formats.Email.Eml.Examples

open IMF IMF.FieldValues Mime
open MimeExamples (bytes field snow)
open Integration.Examples (original mail rawKey pairKey coreView pair read loc rawUid)
open Wire.Examples (oldDateField legacyWire legacy)

set_option maxRecDepth 16000

theorem original_parses : hook.mail? original = some mail := by decide +kernel

def snapshot : Integration.Snapshot Message.Reading String Unit Nat Unit String Unit :=
  { Integration.Examples.snapshot with hook := Eml.hook }

theorem verified_raw : snapshot.index.message? (.raw rawKey) = some mail :=
  snapshot.raw_message_iff.mpr ⟨original, Integration.Examples.pair_exact, original_parses⟩

theorem faithful_pair : pair.Faithful (Integration.rawReader read) hook.parses :=
  snapshot.faithful_iff.mpr ⟨mail, verified_raw, rfl⟩

theorem source_and_body :
    (Dasl.Object.parsedRaw pair).ExactSource (Integration.rawReader read) original ∧
    (Integration.storedMail pair.parsed).core.body = "A\nB" ∧ mail.core.body = "A\r\nB" ∧
    ∀ b, ¬ (Dasl.Object.parsed coreView).ExactSource (Integration.rawReader read) b :=
  ⟨Integration.Examples.pair_exact, rfl, rfl, Integration.Examples.core_has_no_source⟩

theorem mailbox_roles :
    ⟨"s@b", none⟩ ∈ snapshot.senderAt (loc rawUid) (.header .sender) ∧
    ⟨"list@b", some 2⟩ ∈ snapshot.recipientAt (loc rawUid) (.header .to) ∧
    ⟨"expanded@b", some 3⟩ ∈ snapshot.recipientAt (loc rawUid) (.envelope ()) := by
  let p : Schema.Placement CAS.ContentKey Unit := ⟨rawUid, .raw rawKey, ()⟩
  have placed : snapshot.store.placement? (loc rawUid) = some p := by decide +kernel
  refine ⟨(snapshot.mem_headerSenderAt ..).mpr ⟨p, placed, ⟨mail, verified_raw, by decide⟩, by simp [CAS.Candidate, snapshot, Integration.Examples.snapshot]⟩,
    (snapshot.mem_headerRecipientAt ..).mpr ⟨p, placed, ⟨mail, verified_raw, by decide⟩, by simp [CAS.Candidate, snapshot, Integration.Examples.snapshot]⟩, ?_⟩
  have raw : snapshot.index.content.raw rawKey = some original := Integration.Examples.raw_hit
  have lookup : snapshot.store.messages p.message = some (.inl original) := by
    change (snapshot.index.content.raw rawKey).map Sum.inl = _
    rw [raw]
    rfl
  exact (snapshot.mem_envelopeRecipientAt ..).mpr ⟨p, placed,
    ⟨⟨some "bounce@b", ["expanded@b"]⟩, ⟨_, lookup⟩, rfl, by decide⟩,
    by simp [CAS.Candidate, snapshot, Integration.Examples.snapshot]⟩

theorem rows_agree (f : CAS.RecipientField) :
    snapshot.index.recipientRows (.semantic pairKey) (.header f) =
      snapshot.index.recipientRows (.raw rawKey) (.header f) :=
  snapshot.faithful_recipientRows (both := pair) (key := pairKey)
    Integration.Examples.pair_hit faithful_pair f

def secondWire := ("Date: 2 Jan 1970 01:00:01 +0100\r\nFrom: =?utf-8?Q?Joe?=@example.org\r\n" ++
  "Subject: =?UTF-8?Q?caf=C3=A9?= =?US-ASCII?Q?_news?=\r\nBcc:\r\n\r\nreport").toUTF8

def secondMail : Dasl.Mail where
  core := ⟨["=?utf-8?Q?Joe?=@example.org"], 86401, "report"⟩
  headers := some { subject := some " café news", destinations := { bcc := some [] }, extra := () }

theorem independent_plain : hook.mail? secondWire = some secondMail := by decide +kernel

def otherSpelling := ("from: a@b\r\nSender: s@b\r\nTo: list@b\r\n" ++
  "Date: Thu, 1 Jan 1970 00:00:00 +0000\r\n\r\nA\r\nB").toUTF8

theorem parsed_collision : original ≠ otherSpelling ∧ hook.mail? original = hook.mail? otherSpelling :=
  ⟨by decide +kernel, original_parses.trans (by decide +kernel)⟩

theorem failures :
    (Plain.parse? ("From:a@b\r\nDate: 31 Feb 2000 01:02:03 +0000\r\n").toUTF8).isNone ∧
    (Plain.parse? ("From:a@b\r\nFrom:c@d\r\nDate: 1 Jan 1970 00:00:00 +0000\r\n").toUTF8).isNone ∧
    (Plain.parse? (MimeExamples.eml.toByteArray)).isNone := by decide +kernel

theorem obsolete_only :
    Reads { production := .receive } legacyWire (.plain legacy) ∧
    ¬ ∃ r, Reads {} legacyWire (.plain r) := by
  refine ⟨.plain (Wire.Examples.legacy_received _) ?_ (by decide), ?_⟩
  · intro h mem
    simp [legacy, Message.Layout.headers] at mem
    rcases mem with rfl | rfl <;> decide +kernel
  · rintro ⟨r, h⟩
    cases h with
    | plain hr _ _ => exact Wire.Examples.legacy_modern_rejected _ ⟨r, hr⟩

def utfFrom : Message.Header := ⟨field "From" "é@例.test", Message.AddressReading.mailboxList (bytes "é@例.test") []⟩
def direct : Message.Reading := ⟨.current [] [oldDateField, utfFrom, snow], some (bytes "本文")⟩
def directWire := bytes "Date: Fri, 21 Nov 1997 09:55:06 -0600\r\nFrom:é@例.test\r\nSubject:☃\r\n\r\n本文"

theorem direct_utf8 : Reads { alphabet := .utf8 } directWire (.plain direct) := by
  refine .plain ⟨by decide +kernel, (by change Wire.framed .utf8 .modern _; decide +kernel),
    ⟨rfl, by decide +kernel, by decide +kernel⟩, ?_⟩ ?_ (by decide +kernel)
  · intro h mem
    simp [direct, Message.Layout.headers] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨by decide, ⟨rfl, by decide⟩, rfl, rfl, Wire.simple_date (by decide +kernel) _ .utf8⟩
    · exact ⟨by decide, ⟨rfl, by decide⟩, rfl, Or.inr (by decide +kernel),
        .mailboxList ⟨[], Wire.Examples.utf8Mailbox, []⟩, by decide +kernel, rfl, rfl⟩
    · exact MimeExamples.snow_valid
  · intro h mem
    simp [direct, Message.Layout.headers] at mem
    rcases mem with rfl | rfl | rfl <;> decide +kernel

theorem direct_rejects_ascii (p : FieldValues.Profile) :
    Wire.frame? .ascii p directWire = none := by cases p <;> decide +kernel

theorem body_only_is_not_global {ctx h w m use payload} :
    ¬ Mime.Entity.Body MimeExamples.ascii ctx h w
      (.globalMessage m {} (.leaf use payload)) := by
  intro body
  obtain high | ⟨depth, high⟩ := global_headers body
  · contradiction
  · cases depth <;> contradiction

theorem boundaries :
    (project? MimeExamples.outer).isNone ∧
    Entity.plan? .conforming (reader {}).caps .ordinary
      { media := some ⟨"message", "rfc822", []⟩, mechanism := some "base64" } = none ∧
    Transfer.decode? .strictWire .base64 (bytes "!YQ==") = none ∧
    Transfer.decode? .strictWire .eightBit [255] = some [255] ∧
    Transfer.decode? .strictWire .sevenBit [255] = none ∧
    I18n.measureLine? (bytes "☃") = some ⟨3, 1⟩ := by decide +kernel

end Silmaril.Formats.Email.Eml.Examples
