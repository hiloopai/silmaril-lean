module

public import Silmaril.Formats.Email.Category.Defs
public import Silmaril.Formats.Email.Dasl.Thms

@[expose] public section

namespace Silmaril.Formats.Email.Dasl

open CategoryTheory

/-- Constructor-selective views of the existing wire decoder, without changing
its input format or reinterpreting its payload. -/
abbrev rawLinkParser : Parser where
  Input := ByteArray
  Output := RawCid
  retention := .rawLink
  parse b := (Object.decode? b).bind fun | .bare key => some key | _ => none

abbrev parsedParser : Parser where
  Input := ByteArray
  Output := Parsed
  retention := .parsed
  parse b := (Object.decode? b).bind fun | .parsed view => some view | _ => none

abbrev pairedParser : Parser where
  Input := ByteArray
  Output := WithRaw
  retention := .parsedPlusRaw
  parse b := (Object.decode? b).bind fun | .parsedRaw both => some both | _ => none

/-- Decode the existing bare DASL shape, without a wire encoding step. -/
abbrev rawLinkNodeParser : Parser := ⟨Node, RawCid, .rawLink, Shape.raw.decode?⟩

/-- Decode the existing parsed-only DASL shape, without a wire encoding step. -/
abbrev parsedNodeParser : Parser := ⟨Node, Parsed, .parsed, Shape.parsed.decode?⟩

/-- Project every successful paired wire decode to a bare DASL node.
Shape encoding is total, so this does not require a wire certificate. -/
def toRawLinkNode : pairedParser ⟶ rawLinkNodeParser where
  transport b := (pairedParser.parse b).map fun both => Shape.raw.encode both.raw
  project := WithRaw.raw
  profile_le := le_top
  preserves {x both} h := by
    change ((pairedParser.parse x).map _).bind Shape.raw.decode? = some both.raw
    rw [h]
    exact Shape.raw.recovers both.raw

/-- Project every successful paired wire decode to a parsed-only DASL node. -/
def toParsedNode : pairedParser ⟶ parsedNodeParser where
  transport b := (pairedParser.parse b).map fun both => Shape.parsed.encode both.parsed
  project := WithRaw.parsed
  profile_le := le_top
  preserves {x both} h := by
    change ((pairedParser.parse x).map _).bind Shape.parsed.decode? = some both.parsed
    rw [h]
    exact Shape.parsed.recovers both.parsed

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
      some ⟨block, fun _ hit => Option.some.inj (h.symm.trans hit) ▸ ok⟩
    else none

abbrev projectableParser : Parser :=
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
    change ((pairedParser.parse x.val).bind (fun p => (Object.bare p.raw).encode?)).bind
      rawLinkParser.parse = some both.raw
    rw [hit, Option.bind_some, encoded]
    simp [rawLinkParser, Object.wire_roundtrip encoded]

/-- The target wire format is the canonical parsed-only object. The output
projection drops the link and leaves even the detail and body policy intact. -/
def toParsed : projectableParser ⟶ parsedParser where
  transport b := (pairedParser.parse b.val).bind fun both => (Object.parsed both.parsed).encode?
  project := WithRaw.parsed
  profile_le := le_top
  preserves {x both} h := by
    have hit : pairedParser.parse x.val = some both := h
    obtain ⟨block, encoded⟩ := Option.isSome_iff_exists.mp (x.property _ hit).2
    change ((pairedParser.parse x.val).bind (fun p => (Object.parsed p.parsed).encode?)).bind
      parsedParser.parse = some both.parsed
    rw [hit, Option.bind_some, encoded]
    simp [parsedParser, Object.wire_roundtrip encoded]

end Silmaril.Formats.Email.Dasl
