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

end Silmaril.Formats.Email.Eml.MimeExamples
