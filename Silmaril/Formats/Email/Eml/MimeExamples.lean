module

import all Init.Data.List.SplitOn.Basic
import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year
public import Silmaril.Formats.Email.Eml.Plain
public import Silmaril.Formats.Email.IMF.Wire.Examples

/-! # An ASCII multipart containing a digest and a base64 international message -/

@[expose] public section

namespace Silmaril.Formats.Email.Eml.MimeExamples

open IMF IMF.FieldValues Mime

set_option maxRecDepth 12000

def bytes (s : String) : Octets := s.toUTF8.data.toList

def field (name value : String) : Message.RawField := ⟨bytes name, [], bytes value⟩

def checked (name value : String)
    (ok : (Plain.checkedHeader? (field name value)).isSome := by decide +kernel) : Plain.CheckedHeader :=
  (Plain.checkedHeader? (field name value)).get ok

def reading (hs : List Plain.CheckedHeader) (body : Option Octets) : Message.Reading :=
  ⟨.current [] (hs.map Subtype.val), body⟩

theorem fields_ok {hs : List Plain.CheckedHeader} {b} {h : Message.Header}
    (hm : h ∈ (reading hs b).layout.headers) :
    h.Valid Wire.grammar .modern .rfc5322 .current ∧ h.interpret?.isSome := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp (show h ∈ hs.map Subtype.val from hm)
  exact c.property

def frame (r : Message.Reading) := (mimeFrame? r.frame).getD ⟨[], [], none⟩

def outerFields := [checked "From" " a@b", checked "Date" " 1 Jan 1970 00:00:00 +0000",
  checked "MIME-Version" " 1.0", checked "Content-Type" " multipart/mixed; boundary=B"]

def article := reading [checked "Subject" " news"] (some (bytes "hi"))
def digestHeader := checked "Content-Type" " multipart/digest; boundary=D"
def globalType := checked "Content-Type" " message/global"
def base64Field := checked "Content-Transfer-Encoding" " base64"

def snow : Message.Header :=
  ⟨field "Subject" "☃", Unstructured.scalars [(none, bytes "☃")] []⟩

def international : Message.Reading := ⟨.current [] [snow], some (bytes "ok")⟩
def payload := bytes "Subject:☃\r\n\r\nok"
def globalEncoded := bytes "U3ViamVjdDrimIMNCg0Kb2s="
def digestWire := bytes "--D\r\n\r\nSubject: news\r\n\r\nhi\r\n--D--"
def outerBody := bytes ("--B\r\nContent-Type: multipart/digest; boundary=D\r\n\r\n" ++
  "--D\r\n\r\nSubject: news\r\n\r\nhi\r\n--D--\r\n--B\r\n" ++
  "Content-Type: message/global\r\nContent-Transfer-Encoding: base64\r\n\r\n" ++
  "U3ViamVjdDrimIMNCg0Kb2s=\r\n--B--")
def outer := reading outerFields (some outerBody)
def eml := bytes ("From: a@b\r\nDate: 1 Jan 1970 00:00:00 +0000\r\n" ++
  "MIME-Version: 1.0\r\nContent-Type: multipart/mixed; boundary=B\r\n\r\n") ++ outerBody

def textUse := Entity.LeafUse.textPlain "us-ascii"
def utfHeaders : Entity.Headers := { internationalValues := true }
def digest : Entity.Headers := { media := some ⟨"multipart", "digest", [("boundary", "D")]⟩ }
def globalHeaders : Entity.Headers := { media := some ⟨"message", "global", []⟩, mechanism := some "base64" }
def mixed : Entity.Headers where
  media := some ⟨"multipart", "mixed", [("boundary", "B")]⟩
  version := some Entity.version10

def nested := Entity.Content.encapsulated article {} (.leaf textUse (bytes "hi"))
def digests := Entity.Content.multipart .digest [({}, nested)]
def globalValue := Entity.Content.globalMessage international utfHeaders (.leaf textUse (bytes "ok"))
def result := Entity.Content.multipart .mixed [(digest, digests), (globalHeaders, globalValue)]

def ascii := reader {}
def utf := ascii.embedded true

theorem snow_valid : snow.Valid (grammar .utf8) .modern .rfc5322 .current := by
  refine ⟨by decide, ⟨rfl, by decide⟩, rfl, rfl, Or.inl rfl, ?_⟩
  intro c hc
  change c ∈ [⟨.vchar, bytes "☃", bytes "☃"⟩] at hc
  simp only [List.mem_singleton] at hc
  subst c
  exact Wire.lexicon_reads_iff.mpr ⟨bytes "☃", by decide +kernel⟩

theorem global_frame : Entity.MessageFrame utf.imf .embedded payload (frame international) international utfHeaders := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
      ⟨rfl, by decide, by decide⟩, ?_⟩, ?_, by decide +kernel⟩,
    ⟨by decide +kernel, nofun⟩, Or.inl rfl, by decide +kernel⟩
  · intro h hm
    obtain rfl : h = snow := List.mem_singleton.mp hm
    exact snow_valid
  · intro h hm
    obtain rfl : h = snow := List.mem_singleton.mp hm
    rfl

theorem global_body : Entity.Body ascii .ordinary globalHeaders globalEncoded globalValue :=
  .globalMessage (k := .base64) (by decide +kernel) (Transfer.decode?_iff.mp (by decide +kernel))
    global_frame (.leaf (k := .sevenBit) (by decide) (Transfer.decode?_iff.mp (by decide +kernel))) (Or.inl rfl)

theorem article_frame : Entity.MessageFrame (ascii.embedded false).imf .embedded
    (bytes "Subject: news\r\n\r\nhi") (frame article) article {} := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
      ⟨rfl, by decide +kernel, by decide +kernel⟩, fun h hm => (fields_ok hm).1⟩,
      fun h hm => (fields_ok hm).2, by decide +kernel⟩,
    ⟨by decide +kernel, nofun⟩, Or.inl rfl, by decide +kernel⟩

def part (hs : List Plain.CheckedHeader) (b : Octets) := frame (reading hs (some b))

theorem part_frame (hs : List Plain.CheckedHeader) (b : Octets) (h : Entity.Headers)
    (hf : (part hs b).Exact (part hs b).octets)
    (scan : Wire.frame? .ascii .modern (part hs b).header =
      some ⟨hs.map (·.val.raw), none⟩)
    (fields : (hs.map (·.val.raw)).mapM mimeField? = some (part hs b).fields)
    (hh : Entity.HeaderSyntax ascii.imf.msgId .part (part hs b).fields h) :
    Entity.PartFrame ascii.imf (part hs b).octets (part hs b) h :=
  ⟨hf, ⟨hs.map Subtype.val, .current, by simpa only [List.map_map, Function.comp_def] using scan,
    by simpa only [List.map_map, Function.comp_def] using fields, fun _ hm => fields_ok (b := none) hm⟩, hh⟩

local macro "checked_part" : tactic => `(tactic|
  exact part_frame _ _ _ ⟨rfl, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, nofun⟩)

def digestChild := part [] (bytes "Subject: news\r\n\r\nhi")
def digestPart := part [digestHeader] digestWire
def globalPart := part [globalType, base64Field] globalEncoded

theorem digest_body : Entity.Body ascii .ordinary digest digestWire digests := by
  apply Entity.Body.multipart (k := .sevenBit) (boundary := "D") (p := digestWire)
    (split := ⟨none, [digestChild.octets], none⟩) (by decide +kernel)
    (Transfer.decode?_iff.mp (by decide +kernel)) (Entity.splitMultipart?_iff.mp (by decide +kernel))
  refine .cons (f := digestChild) ?_ (.encapsulated (k := .sevenBit) (by decide)
    (Transfer.decode?_iff.mp (by decide +kernel)) article_frame
    (.leaf (k := .sevenBit) (by decide) (Transfer.decode?_iff.mp (by decide +kernel)))) .nil
  checked_part

theorem whole_mime : Reads {} eml (.mime outer mixed result) := by
  refine .mime (by decide +kernel) ⟨frame outer, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
      ⟨rfl, by decide +kernel, by decide +kernel⟩, fun h hm => (fields_ok hm).1⟩,
      fun h hm => (fields_ok hm).2, by decide +kernel⟩,
    ⟨by decide +kernel, nofun⟩, rfl⟩, ?_⟩
  apply Entity.Body.multipart (k := .sevenBit) (boundary := "B") (p := outerBody)
    (split := ⟨none, [digestPart.octets, globalPart.octets], none⟩) (by decide +kernel)
    (Transfer.decode?_iff.mp (by decide +kernel)) (Entity.splitMultipart?_iff.mp (by decide +kernel))
  exact .cons (f := digestPart) (by checked_part) digest_body
    (.cons (f := globalPart) (by checked_part) global_body .nil)

/-- The bytes 00 FF are a binary MIME body, including a non-UTF-8 byte.
They require a compatible outer carrier even with entirely ASCII headers. -/
def binaryFields := [checked "From" " a@b", checked "Date" " 1 Jan 1970 00:00:00 +0000",
  checked "MIME-Version" " 1.0", checked "Content-Type" " application/octet-stream",
  checked "Content-Transfer-Encoding" " binary"]
def binaryReading := reading binaryFields (some [0, 255])
def binaryWire := bytes ("From: a@b\r\nDate: 1 Jan 1970 00:00:00 +0000\r\nMIME-Version: 1.0\r\n" ++
  "Content-Type: application/octet-stream\r\nContent-Transfer-Encoding: binary\r\n\r\n") ++ [0, 255]
def binaryHeaders : Entity.Headers where
  version := some Entity.version10
  media := some ⟨"application", "octet-stream", []⟩
  mechanism := some "binary"

theorem binary_mime : Reads { carrier := some .binary } binaryWire
    (.mime binaryReading binaryHeaders (.leaf .declared [0, 255])) := by
  refine .mime (Or.inl rfl) ⟨frame binaryReading,
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
        ⟨rfl, by decide +kernel, by decide +kernel⟩, fun h hm => (fields_ok hm).1⟩,
        fun h hm => (fields_ok hm).2, by decide +kernel⟩, ⟨by decide +kernel, nofun⟩, rfl⟩,
    .leaf (k := .binary) (by decide +kernel) (Transfer.decode?_iff.mp (by decide +kernel))⟩

theorem binary_rejects_seven_bit {r h v} : ¬ Reads {} binaryWire (.mime r h v) := by
  intro d
  cases d with | mime outer _ => exact (by decide +kernel : ¬ Transfer.Domain.sevenBit.Accepts binaryWire) outer

/-- A body part may itself supply the only direct international header.
Its typed Content-Description comes from the part bytes after splitting. -/
def desc : Message.Header := ⟨field "Content-Description" "☃", Unstructured.scalars [(none, bytes "☃")] []⟩
def descFrame : Entity.Frame := ⟨bytes "Content-Description:☃\r\n", [⟨"Content-Description", "☃"⟩], some [65]⟩
def descHeaders : Entity.Headers := { description := some "☃", internationalValues := true }
def descValue : Entity.Content Message.Reading := .leaf textUse [65]

theorem international_part : Entity.PartEntity utf .ordinary descFrame.octets descHeaders descValue ∧
    (Entity.Content.multipart .mixed [(descHeaders, descValue)]).InternationalPart := by
  refine ⟨⟨descFrame, ⟨⟨rfl, by decide +kernel, by decide⟩, ⟨[desc], .current, by decide +kernel,
    by decide +kernel, ?_⟩, ⟨by decide +kernel, nofun⟩⟩, .leaf (k := .sevenBit) (by decide)
    (Transfer.decode?_iff.mp (by decide))⟩, 1, rfl⟩
  intro h hm
  obtain rfl := List.mem_singleton.mp hm
  exact ⟨⟨by decide, ⟨rfl, by decide⟩, rfl, snow_valid.2.2.2⟩, rfl⟩

end Silmaril.Formats.Email.Eml.MimeExamples
