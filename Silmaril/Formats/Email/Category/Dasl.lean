module

public import Silmaril.Formats.Email.Category.Defs
public import Silmaril.Formats.Email.Dasl.Thms

@[expose] public section

namespace Silmaril.Formats.Email.Dasl

open CategoryTheory

/-- Constructor-selective views of the existing wire decoder, without changing
its input format or reinterpreting its payload. -/
def rawLinkParser : Parser where
  Input := ByteArray
  Output := RawCid
  retention := .rawLink
  parse b := (Object.decode? b).bind fun | .bare key => some key | _ => none

def parsedParser : Parser where
  Input := ByteArray
  Output := Parsed
  retention := .parsed
  parse b := (Object.decode? b).bind fun | .parsed view => some view | _ => none

def pairedParser : Parser where
  Input := ByteArray
  Output := WithRaw
  retention := .parsedPlusRaw
  parse b := (Object.decode? b).bind fun | .parsedRaw both => some both | _ => none

/-- The same paired wire bytes, with evidence that every successful decode
has bounded canonical encodings of its two projections. No EML or CAS access
is needed, and no encode-totality claim about arbitrary bytes is required. -/
def ProjectablePair (block : ByteArray) : Prop :=
  ∀ both, pairedParser.parse block = some both →
    (Object.bare both.raw).encode?.isSome ∧ (Object.parsed both.parsed).encode?.isSome

abbrev ProjectableBlock := {block : ByteArray // ProjectablePair block}

/-- Validate a successful paired block and check both projection encodings.
The ordinary decoder does not perform these extra checks. -/
def certifyPair? (block : ByteArray) : Option ProjectableBlock :=
  match h : pairedParser.parse block with
  | none => none
  | some both =>
    if ok : (Object.bare both.raw).encode?.isSome ∧ (Object.parsed both.parsed).encode?.isSome then
      some ⟨block, fun other hit => Option.some.inj (h.symm.trans hit) ▸ ok⟩
    else none

def projectableParser : Parser :=
  ⟨ProjectableBlock, WithRaw, .parsedPlusRaw, fun x => pairedParser.parse x.val⟩

def forgetCertificate : projectableParser ⟶ pairedParser where
  transport b := some b.val
  project := id
  profile_le := le_rfl
  preserves h := h

/-- The target wire format is the canonical bare object. The output projection
is just `WithRaw.raw`: it neither resolves nor computes a CID. -/
def toRawLink : projectableParser ⟶ rawLinkParser where
  transport b := (pairedParser.parse b.val).bind fun both => (Object.bare both.raw).encode?
  project := WithRaw.raw
  profile_le := le_top
  preserves {x both} h := by
    have hit : pairedParser.parse x.val = some both := h
    obtain ⟨block, encoded⟩ := Option.isSome_iff_exists.mp (x.property _ hit).1
    simp [hit, encoded, rawLinkParser, Object.wire_roundtrip encoded]

/-- The target wire format is the canonical parsed-only object. The output
projection drops the link and leaves even the detail and body policy intact. -/
def toParsed : projectableParser ⟶ parsedParser where
  transport b := (pairedParser.parse b.val).bind fun both => (Object.parsed both.parsed).encode?
  project := WithRaw.parsed
  profile_le := le_top
  preserves {x both} h := by
    have hit : pairedParser.parse x.val = some both := h
    obtain ⟨block, encoded⟩ := Option.isSome_iff_exists.mp (x.property _ hit).2
    simp [hit, encoded, parsedParser, Object.wire_roundtrip encoded]

end Silmaril.Formats.Email.Dasl
