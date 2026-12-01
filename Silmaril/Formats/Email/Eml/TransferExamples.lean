module

import all Init.Data.List.SplitOn.Basic
import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year
public import Silmaril.Formats.Email.Eml.MimeExamples

/-! # RFC 2045 §6.7 transport padding on an encapsulated message/global -/

@[expose] public section

namespace Silmaril.Formats.Email.Eml.TransferExamples

open IMF Mime Entity Transfer
open MimeExamples (bytes checked reading frame fields_ok globalType global_frame payload globalValue textUse)

def fields := [checked "From" " a@b", checked "Date" " 1 Jan 1970 00:00:00 +0000",
  checked "MIME-Version" " 1.0", globalType, checked "Content-Transfer-Encoding" " quoted-printable"]
def message (b : Octets) := reading fields (some b)
def headers : Headers where
  media := some ⟨"message", "global", []⟩
  mechanism := some "quoted-printable"
  version := some version10

def wire (b : Octets) := bytes ("From: a@b\r\nDate: 1 Jan 1970 00:00:00 +0000\r\n" ++
  "MIME-Version: 1.0\r\nContent-Type: message/global\r\nContent-Transfer-Encoding: quoted-printable\r\n\r\n") ++ b

/-- A transport added SP HTAB at a hard break. The enclosed Subject contains a snowman. -/
def padded := bytes "Subject:=E2=98=83 \t\r\n\r\nok"
def receiver : Profile := { transfer := .receive }

private theorem padded_frame (role : MessageRole) : MessageFrame (reader receiver).imf role
    (wire padded) (frame (message padded)) (message padded) headers := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
      ⟨rfl, by decide, by cases role <;> decide +kernel⟩, fun h hm => (fields_ok hm).1⟩,
      fun h hm => (fields_ok hm).2, by decide +kernel⟩, ⟨by decide +kernel, nofun⟩, ?_⟩
  cases role with
  | top => rfl
  | embedded => exact ⟨Or.inr rfl, by decide +kernel⟩

private theorem padded_body : Body (reader receiver) .ordinary headers padded globalValue :=
  .globalMessage (k := .quotedPrintable) (by decide +kernel)
    (decode?_iff.mp (by decide +kernel)) global_frame
    (.leaf (k := .sevenBit) (by decide) (decode?_iff.mp (by decide +kernel))) (Or.inl rfl)

theorem padded_reads : Reads receiver (wire padded) (.mime (message padded) headers globalValue) :=
  .mime (by decide +kernel) ⟨_, padded_frame .top, padded_body⟩

/-- The same receive-only transformation one level below a 7bit message/rfc822. -/
theorem nested_padding : Body (reader receiver) .ordinary
    { media := some ⟨"message", "rfc822", []⟩ } (wire padded)
    (.encapsulated (message padded) headers globalValue) :=
  .encapsulated (k := .sevenBit) (by decide +kernel)
    (decode?_iff.mp (by decide +kernel)) (padded_frame .embedded) padded_body

private theorem global_requires {M : Type} {r : Reader M} {ctx h w v k}
    (hp : plan? r.policy r.caps ctx h = some (.globalMessage k)) (d : Body r ctx h w v) :
    ∃ p f m ih, Decodes r.transfer k w p ∧ MessageFrame (r.embedded true).imf .embedded p f m ih := by
  cases d with
  | globalMessage plan decoded framed _ _ =>
    rw [hp] at plan
    cases plan
    exact ⟨_, _, _, _, decoded, framed⟩
  | _ => simp_all

/-- Inversion starts with arbitrary readings of the complete file. Deterministic
framing and field normalization force the CTE and the exact inner IMF input. -/
private theorem inner_obligation {mode : TransferMode} {b v}
    (scanned : Wire.scan (wire b) = some (message b).frame)
    (d : Reads { transfer := mode } (wire b) v) :
    ∃ p r, Decodes mode.receiver .quotedPrintable b p ∧ Wire.scan p = some (Message.Reading.frame r) := by
  cases d with
  | plain hm _ noMime =>
    have eq := Option.some.inj ((Wire.reads_scan hm).symm.trans scanned)
    rw [eq] at noMime
    contradiction
  | @mime r h v _ entity =>
    obtain ⟨f, ⟨_, ⟨hm, _, adapted⟩, ⟨norm, _⟩, _⟩, body⟩ := entity
    have eq := Option.some.inj ((hm.1 ▸ hm.2.1.1).symm.trans scanned)
    rw [eq] at adapted
    have same : mimeFrame? (message b).frame = some (frame (message b)) := by rfl
    obtain rfl := Option.some.inj (adapted.symm.trans same)
    have known : headers? .message (frame (message b)).fields false = some headers := by
      change headers? .message (frame (message [])).fields false = some headers
      decide +kernel
    obtain rfl := Option.some.inj (norm.symm.trans known)
    obtain ⟨p, _, inner, _, decoded, framed⟩ := global_requires
      (k := .quotedPrintable) (by
        change plan? MimeExamples.ascii.policy MimeExamples.ascii.caps .ordinary headers = _
        decide +kernel) body
    have innerSyntax := framed.2.1.1
    exact ⟨p, inner, decoded, innerSyntax.1 ▸ innerSyntax.2.1.1⟩

theorem padded_rejects_strict (v) : ¬ Reads {} (wire padded) v := by
  intro d
  obtain ⟨p, _, decoded, _⟩ := inner_obligation (mode := .strict) (by decide +kernel) d
  have failed : decode? .strictWire .quotedPrintable padded = none := by decide +kernel
  have yes : decode? .strictWire .quotedPrintable padded = some p := decode?_iff.mpr decoded
  rw [failed] at yes
  contradiction

/-- The outer QP is valid even for the strict mode. The decoded header has no colon. -/
def malformed := bytes "bad header\r\n\r\nok"

theorem malformed_rejected (mode : TransferMode) (v) : ¬ Reads { transfer := mode } (wire malformed) v := by
  intro d
  obtain ⟨p, inner, decoded, scanned⟩ := inner_obligation (by decide +kernel) d
  have identity : decode? mode.receiver .quotedPrintable malformed = some malformed := by
    cases mode <;> decide +kernel
  obtain rfl : p = malformed := Option.some.inj ((decode?_iff.mpr decoded).symm.trans identity)
  have failed : Wire.scan malformed = none := by decide +kernel
  rw [failed] at scanned
  contradiction

/-- Both modes use the exact outer carrier. In particular opting in to tolerant
transfer cannot admit a zero or a high octet on the seven-bit MIME route. -/
theorem carrier_required (mode : TransferMode) {r h v} :
    ¬ Reads { transfer := mode } MimeExamples.binaryWire (.mime r h v) := by
  intro d
  cases d with
  | mime dom _ => exact (by decide +kernel : ¬ Domain.sevenBit.Accepts MimeExamples.binaryWire) dom

theorem receive_boundaries :
    let r := reader receiver
    decode? r.transfer .base64 (bytes "Y Q==") = some [97] ∧
    decode? r.transfer .base64 (bytes "Y=Q=") = none ∧
    decode? r.transfer .sevenBit [255] = none ∧ decode? r.transfer .eightBit [0] = none ∧
    plan? r.policy r.caps .ordinary
      { media := some ⟨"multipart", "mixed", [("boundary", "b")]⟩, mechanism := some "base64" } = none ∧
    plan? r.policy r.caps .ordinary
      { media := some ⟨"message", "rfc822", []⟩, mechanism := some "quoted-printable" } = none := by
  decide +kernel

end Silmaril.Formats.Email.Eml.TransferExamples
