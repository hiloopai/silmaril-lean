module

public import Silmaril.Formats.Email.IMF.I18n.Thms

/-! # Kernel-checked RFC 6532 examples

The fixture pins all syntax except three lexical spans. It exercises lexical
substitution at real field positions without defining the RFC 5322 grammar. -/

namespace Silmaril.Formats.Email.IMF.I18n.Examples

open Mime Mime.Transfer

private def bytes (s : String) : Octets := Utf8.encode s.toList

-- One base alternative common to all seven lexical sites.
private def base : Lexicon := fun _ => {([0x61] : Octets)}
private def literal (w : Octets) : Grammar := Grammar.fixed {w}

private def mailbox : Grammar :=
  (Grammar.terminal .atext).seq ((literal [0x40]).seq (Grammar.terminal .atext))

private def fromPrefix := bytes "Date: Tue, 1 Dec 2026 12:00:00 +0000\r\nFrom: "
private def subjectPrefix := bytes ".test\r\nSubject: "
private def ending := bytes "\r\n\r\n"

private def fixture : Grammar :=
  (literal fromPrefix).seq (mailbox.seq ((literal subjectPrefix).seq
    ((Grammar.terminal .vchar).seq (literal ending))))

private def eml (localPart label subject : Octets) : Octets :=
  fromPrefix ++ ((localPart ++ ([0x40] ++ label)) ++ (subjectPrefix ++ (subject ++ ending)))

private theorem eml_mem {l : Lexicon} {localPart label subject : Octets}
    (hp : localPart ∈ l .atext) (hd : label ∈ l .atext) (hs : subject ∈ l .vchar) :
    eml localPart label subject ∈ fixture l :=
  Language.append_mem_mul rfl (Language.append_mem_mul
    (Language.append_mem_mul hp (Language.append_mem_mul rfl hd))
    (Language.append_mem_mul rfl (Language.append_mem_mul hs rfl)))

theorem ascii_mailbox_inclusion : mailbox base ≤ mailbox (apply6532 base) :=
  mailbox.ascii_le_utf8 base

theorem ascii_message_inclusion : fixture base ≤ fixture (apply6532 base) :=
  fixture.ascii_le_utf8 base

example : eml [0x61] [0x61] [0x61] ∈ fixture (apply6532 base) :=
  ascii_message_inclusion (eml_mem (l := base) rfl rfl rfl)

-- From: é@例.test and Subject: 🙂. All three inputs are literal wire octets.
private def localPart : Octets := [0xc3, 0xa9]
private def label : Octets := [0xe4, 0xbe, 0x8b]
private def subject : Octets := [0xf0, 0x9f, 0x99, 0x82]

private theorem local_ok : localPart ∈ utf8NonAscii := by decide +kernel
private theorem label_ok : label ∈ utf8NonAscii := by decide +kernel
private theorem subject_ok : subject ∈ utf8NonAscii := by decide +kernel

theorem international_message : eml localPart label subject ∈ fixture (apply6532 base) :=
  eml_mem (l := apply6532 base) (Or.inr local_ok) (Or.inr label_ok) (Or.inr subject_ok)

example : Span utf8NonAscii [0xc3, 0xa9, 0x40, 0x61] localPart [0x40, 0x61] :=
  ⟨rfl, local_ok⟩

-- The next token may itself be malformed. Only the consumed scalar is checked.
example : takeNonAscii? [0xc3, 0xa9, 0xff] = some (localPart, [0xff]) :=
  takeNonAscii?_iff.mpr ⟨rfl, local_ok⟩

example : takeNonAscii? [0xed, 0xa0, 0x80, 0x61] = none := by decide +kernel
example : takeNonAscii? [0x61, 0xc3, 0xa9] = none := by decide +kernel

-- All six extensions accept one non-ASCII scalar. An ASCII field name cannot
-- acquire that scalar through any change to its RFC 5322 ftext production.
example (r : Rule) (h : r ≠ .ftext) : subject ∈ apply6532 base r := by
  rw [apply6532_extended _ _ h]
  exact Or.inr subject_ok

example : localPart ∉ apply6532 base .ftext := by
  change localPart ≠ [0x61]
  decide

private theorem rejectAtext {w : Octets} (other : w ≠ [0x61]) (bad : w ∉ utf8NonAscii) :
    w ∉ apply6532 base .atext := fun h => h.elim other bad

example : [0xc0, 0xaf] ∉ apply6532 base .atext := rejectAtext (by decide) (by decide +kernel)
example : [0xe0, 0x80, 0xaf] ∉ apply6532 base .atext := rejectAtext (by decide) (by decide +kernel)
example : [0xed, 0xa0, 0x80] ∉ apply6532 base .atext := rejectAtext (by decide) (by decide +kernel)
example : [0xf4, 0x90, 0x80, 0x80] ∉ apply6532 base .atext := rejectAtext (by decide) (by decide +kernel)
example : [0xe2, 0x82] ∉ apply6532 base .atext := rejectAtext (by decide) (by decide +kernel)
example : [0xc3, 0x41] ∉ apply6532 base .atext := rejectAtext (by decide) (by decide +kernel)
example : [0x80] ∉ apply6532 base .atext := rejectAtext (by decide) (by decide +kernel)
example : localPart ++ localPart ∉ utf8NonAscii := by decide +kernel

-- The 78-character recommendation can hold on a 156-octet physical line.
private theorem accentLine (n : Nat) :
    measureLine? ((List.replicate n localPart).flatten) = some ⟨n * 2, n⟩ := by
  apply measureLine?_iff.mpr
  refine ⟨?_, ?_, List.replicate n 'é', ?_, ?_⟩
  · simp [List.mem_flatten, List.mem_replicate, localPart]
  · simp [List.mem_flatten, List.mem_replicate, localPart]
  · simp [Utf8.encode, List.flatMap_replicate]; rfl
  · simp [List.length_flatten, localPart]

example : measureLine? ((List.replicate 78 localPart).flatten) = some ⟨156, 78⟩ := accentLine 78
example : (LineLengths.mk 156 78).recommended = true := rfl
example : (LineLengths.mk 158 79).recommended = false := rfl
example : (LineLengths.mk 158 79).withinLimit = true := rfl

-- 499 two-octet scalars fit exactly. The next scalar crosses the bound.
example : measureLine? ((List.replicate 499 localPart).flatten) = some ⟨998, 499⟩ := accentLine 499
example : measureLine? ((List.replicate 500 localPart).flatten) = some ⟨1000, 500⟩ := accentLine 500
example : (LineLengths.mk 998 499).withinLimit = true := rfl
example : (LineLengths.mk 999 500).withinLimit = false := rfl
example : measureLine? [0x61, 13, 10, 32, 0x62] = none := by decide
example : measureLine? [0x61, 0xed, 0xbf, 0xbf] = none := by decide +kernel

-- Original spellings survive NFC-equivalent inputs.
example : measureLine? [0xc3, 0xa9] = some ⟨2, 1⟩ ∧
    measureLine? [0x65, 0xcc, 0x81] = some ⟨3, 2⟩ := by decide +kernel

private def globalType : Entity.MediaType := ⟨"message", "global", []⟩
private def rfc822Type : Entity.MediaType := ⟨"message", "rfc822", []⟩

example (k : Encoding) : transferAllowed Entity.labelAllowed globalType k = true := rfl
example : transferAllowed Entity.labelAllowed rfc822Type .base64 = false := rfl
example : transferAllowed Entity.labelAllowed globalType (.extension "x-test") = true ∧
    decode? .standard (.extension "x-test") [1] = none := by decide

-- Only validated header values enter the §3.7 test, including nested parts.
example : (HeaderValues.mk [bytes "ASCII"] [[bytes "ASCII"], [subject]]).usesGlobal := by decide
example : (HeaderValues.mk [bytes "=?UTF-8?B?w6k=?="] []).usesGlobal = false := by decide

-- The same eight-bit data solely in the body never sets the header flag.
example : ¬ GlobalPayload (fun wire h => wire = eml [0x61] [0x61] [0x61] ++ subject ∧
    h = ⟨[bytes " Tue, 1 Dec 2026 12:00:00 +0000", bytes " a@a.test", bytes " a"], []⟩)
    (eml [0x61] [0x61] [0x61] ++ subject) := by
  rintro ⟨_, ⟨_, rfl⟩, h⟩
  exact (by decide : (HeaderValues.mk _ []).usesGlobal ≠ true) h

-- A fixture relation exposing the source fields from one complete message.
private def readFixture (wire : Octets) (h : HeaderValues) : Prop :=
  ∃ p d s, wire = eml p d s ∧ p ∈ apply6532 base .atext ∧ d ∈ apply6532 base .atext ∧
    s ∈ apply6532 base .vchar ∧ h = ⟨[bytes " Tue, 1 Dec 2026 12:00:00 +0000",
      [32] ++ p ++ [0x40] ++ d ++ bytes ".test", [32] ++ s], []⟩

private theorem payload : GlobalPayload readFixture (eml localPart label subject) :=
  ⟨_, ⟨localPart, label, subject, rfl, Or.inr local_ok, Or.inr label_ok,
    Or.inr subject_ok, rfl⟩, by decide⟩

example : GlobalBody readFixture .standard .base64 (B64.encode (eml localPart label subject))
    (eml localPart label subject) := (base64_globalBody payload).1

example : GlobalBody readFixture .standard .quotedPrintable (QP.encodeBinary (eml localPart label subject))
    (eml localPart label subject) := (quotedPrintable_globalBody payload).1

example : GlobalBody readFixture .standard .eightBit (eml localPart label subject)
    (eml localPart label subject) := ⟨⟨by decide +kernel, rfl⟩, payload⟩

example : ¬ GlobalBody readFixture .standard .sevenBit (eml localPart label subject)
    (eml localPart label subject) := fun h => (by decide +kernel : ¬ Domain.sevenBit.Accepts _) h.1.1

end Silmaril.Formats.Email.IMF.I18n.Examples
