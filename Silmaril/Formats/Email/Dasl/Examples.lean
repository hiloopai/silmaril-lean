module

public import Silmaril.Formats.Email.Dasl.Thms

/-! # Two spellings of a report

The fixture specifies its byte-to-message interpretation explicitly. Every CID, layout
and block check below uses the public codec. -/

@[expose] public section

namespace Silmaril.Formats.Email.Dasl.Examples

open Silmaril.Formats.Dasl

def eml (subjectField : String) (eol := "\r\n") : ByteArray :=
  ("From: a@b" ++ eol ++ "Date: Thu, 1 Jan 1970 00:00:00 +0000" ++ eol ++ subjectField ++
    eol ++ "Bcc:" ++ eol ++ eol ++ "A" ++ eol ++ "B").toUTF8

def original := eml "Subject: Weekly note"
def folded := eml "Subject: Weekly\r\n note"

def report : Mail :=
  { core := { authors := ["a@b"], date := 0, body := "A\r\nB" }
    headers := some { destinations := { bcc := some [] }, subject := some "Weekly note", extra := () } }

def parses (bytes : ByteArray) (m : Mail) : Prop :=
  (bytes = original ∨ bytes = folded) ∧ m = report

def digest : List UInt8 :=
  [0xef, 0xd9, 0x15, 0x34, 0xf1, 0x6e, 0xcd, 0x3d, 0xdf, 0x12, 0x37, 0xd8, 0x2a, 0xee, 0x52, 0xde,
   0x98, 0x59, 0x4c, 0xc6, 0xbe, 0x7f, 0x82, 0x5c, 0x4e, 0x07, 0xa4, 0xa1, 0x56, 0x03, 0xc9, 0xd9]

def key : RawCid := ⟨⟨1 :: 0x55 :: 0x12 :: 0x20 :: digest, by decide⟩, by rfl⟩

set_option maxRecDepth 8192 in
theorem original_cid : RawCid.ofBytes original = key := by decide +kernel

set_option maxRecDepth 8192 in
theorem folding_changes_cid : RawCid.ofBytes folded ≠ key := by decide +kernel

set_option maxRecDepth 8192 in
theorem lf_file_changes_cid : RawCid.ofBytes (eml "Subject: Weekly note" "\n") ≠ key := by decide +kernel

def read (k : RawCid) : Option ByteArray := if k = key then some original else none

def simple := Parsed.project .core .lf report
def structured := Parsed.project .structured .lf report
def both : WithRaw := ⟨structured, key⟩

theorem exact_original : (Object.parsedRaw both).ExactSource read original :=
  Object.exactSource_iff.mpr ⟨key, rfl, by simp [read], by decide, original_cid⟩

theorem faithful : both.Faithful read parses :=
  ⟨original, exact_original, report, ⟨Or.inl rfl, rfl⟩, rfl⟩

theorem folded_fidelity : structured.FaithfulTo parses folded :=
  ⟨report, ⟨Or.inr rfl, rfl⟩, rfl⟩

theorem folded_read_rejected : key.resolve? (fun _ => some folded) = none := by
  simp [RawCid.resolve?, RawCid.Integrity, folding_changes_cid]

/-- A good raw reference can accompany the wrong metadata. -/
theorem wrong_body : ¬ ({ both with parsed := ⟨.lf, .core { report.core with body := "B" }⟩ }
    : WithRaw).Faithful read parses := by
  rintro ⟨_, _, m, ⟨_, rfl⟩, h⟩
  exact (by decide : ("A\nB" : String) ≠ "B") (congrArg (fun p => p.metadata.toCore.body) h)

/-- Dropping modeled headers loses even the distinction between empty and absent Bcc. -/
def withoutBcc : Mail :=
  { report with headers := report.headers.map fun h => { h with destinations := {} } }

theorem lossy_core : Parsed.project .core .lf withoutBcc = simple ∧
    Parsed.project .structured .lf withoutBcc ≠ structured := by decide

abbrev arr (items : List Node) : Node := Encode.list.encode items

def coreNode : Node := arr [arr [.string "a@b"], .i64 0, .string "A\nB"]
def headersNode : Node :=
  arr [arr [], arr [], arr [arr []], arr [], arr [], arr [.string "Weekly note"], arr []]

def simpleNode : Node :=
  arr [.string "silmaril/email/v1", .string "lf", arr [.string "core", coreNode]]
def structuredNode : Node :=
  arr [.string "silmaril/email/v1", .string "lf",
       arr [.string "structured", coreNode, arr [headersNode]]]
def pairedNode : Node :=
  arr [.string "silmaril/email+raw/v1", structuredNode, .ref (.blob key.val)]

theorem bare_node : (Object.bare key).toNode = .ref (.blob key.val) := rfl
theorem simple_node : (Object.parsed simple).toNode = simpleNode := rfl
theorem structured_node : (Object.parsed structured).toNode = structuredNode := rfl
theorem paired_node : (Object.parsedRaw both).toNode = pairedNode := rfl

/-- CBOR tag 42, byte string length 37, identity multibase prefix and binary raw CID. -/
def bareBlock := ([0xd8, 0x2a, 0x58, 0x25, 0, 1, 0x55, 0x12, 0x20] ++ digest).toByteArray

theorem bare_block : (Object.bare key).encode? = some bareBlock := by decide +kernel

theorem bare_block_decodes : Object.decode? bareBlock = some (.bare key) := Object.wire_roundtrip bare_block

/-- Hashing the 41-byte link node gives a different codec and digest from the 83-byte raw report. -/
def bareNodeKey : NodeCid :=
  ⟨⟨[1, 0x71, 0x12, 0x20,
     0x88, 0x8f, 0xae, 0xb1, 0xa0, 0x7a, 0x8b, 0xf4, 0x28, 0xec, 0xb3, 0x1d, 0xcb, 0x18, 0x7c, 0x30,
     0xef, 0xbf, 0xcd, 0x4e, 0x9a, 0x9d, 0x74, 0xa2, 0x11, 0xa6, 0x7e, 0x3c, 0x83, 0xee, 0xd6, 0xa5],
    by decide⟩, by rfl⟩

theorem bare_node_cid : (Object.bare key).cid? = some bareNodeKey :=
  Object.cid?_iff.mpr ⟨bareBlock, bare_block, by decide, by decide +kernel⟩

/-- Independent CBOR vectors for the simple projection and the structured pair.
The date byte occupies one signed-integer slot in the core. -/
def simpleBytes (date : List UInt8) : List UInt8 :=
  [0x83, 0x71] ++ "silmaril/email/v1".toUTF8.data.toList ++ [0x62, 0x6c, 0x66, 0x82, 0x64] ++
  "core".toUTF8.data.toList ++ [0x83, 0x81, 0x63, 0x61, 0x40, 0x62] ++ date ++ [0x63, 0x41, 0x0a, 0x42]

def pairedBytes : List UInt8 :=
  [0x83, 0x75] ++ "silmaril/email+raw/v1".toUTF8.data.toList ++
  [0x83, 0x71] ++ "silmaril/email/v1".toUTF8.data.toList ++ [0x62, 0x6c, 0x66, 0x83, 0x6a] ++
  "structured".toUTF8.data.toList ++ [0x83, 0x81, 0x63, 0x61, 0x40, 0x62, 0, 0x63, 0x41, 0x0a, 0x42,
  0x81, 0x87, 0x80, 0x80, 0x81, 0x80, 0x80, 0x80, 0x81, 0x6b] ++ "Weekly note".toUTF8.data.toList ++
  [0x80] ++ bareBlock.data.toList

set_option maxRecDepth 8192 in
theorem simple_block : (Object.parsed simple).encode? = some (simpleBytes [0]).toByteArray := by decide +kernel

set_option maxRecDepth 8192 in
theorem paired_block : (Object.parsedRaw both).encode? = some pairedBytes.toByteArray := by decide +kernel

theorem simple_block_decodes : Object.decode? (simpleBytes [0]).toByteArray = some (.parsed simple) :=
  Object.wire_roundtrip simple_block

theorem paired_block_decodes : Object.decode? pairedBytes.toByteArray = some (.parsedRaw both) :=
  Object.wire_roundtrip paired_block

set_option maxRecDepth 8192 in
/-- Canonical CBOR unsigned 2^63 exceeds the signed date range by one. -/
theorem date_overflow : Object.decode? (simpleBytes [0x1b, 0x80, 0, 0, 0, 0, 0, 0, 0]).toByteArray = none := by
  decide +kernel

theorem bad_links : Object.fromNode? (.ref (.obj key.val)) = none ∧
    Object.fromNode? (.ref (.blob (NodeCid.ofBlock bareBlock).val)) = none ∧
    Object.fromNode? (.bytes original) = none := by decide

/-- Optional Bcc admits zero or one list of addresses. Two lists violate the grammar. -/
theorem bad_bcc : (Shape.headers.decode? (arr [arr [], arr [], arr [arr [], arr []],
    arr [], arr [], arr [], arr []])) = none := by decide

theorem bad_profile : Object.fromNode? (arr [.string "silmaril/email/v2", .string "lf", coreNode]) = none ∧
    Object.fromNode? (arr [.string "silmaril/email/v1", .string "unknown", arr [.string "core", coreNode]]) = none ∧
    Object.fromNode? (arr [.string "silmaril/email+raw/v1", structuredNode]) = none := by decide

end Silmaril.Formats.Email.Dasl.Examples
