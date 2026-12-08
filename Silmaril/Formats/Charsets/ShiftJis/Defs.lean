module

public import Silmaril.Formats.Charsets.ShiftJis.Mapping.JisX0208.Defs
public import Silmaril.Formats.Charsets.ShiftJis.Mapping.Windows31J.Defs
public import Silmaril.Formats.Charsets.ShiftJis.Mapping.Whatwg.Defs

/-!
# Shift_JIS: the standard, Windows-31J and the WHATWG decoder

Shift_JIS is JIS X 0208 Annex 1: one byte for JIS X 0201 (Roman `20..7E`, halfwidth katakana
`A1..DF`), two bytes for the 94 × 94 cells of JIS X 0208. Lead bytes `81..9F`, `E0..EF` and trail
bytes `40..7E`, `80..FC` address the cells; `pointer?` computes the cell index
`(lead − offset) · 188 + (trail − trail offset)`, which is the JIS X 0208 row-cell index
`94 · (row − 1) + (cell − 1)` and the Encoding Standard's pointer. Three profiles decode it, and
they differ:

* `Profile.jisX0208`, the standard: the Unicode Consortium's `SHIFTJIS.TXT` (6879 characters of
  JIS X 0208; obsolete on unicode.org but the published reference table). `5C` is `¥` and `7E` is
  `‾` (JIS X 0201 Roman), and `815F` is `\`. Lead bytes are `81..9F` and `E0..EF` only. The table
  has no rows for the C0 controls and DEL; this profile decodes `00..1F` and `7F` as `U+0000..U+001F`
  and `U+007F` (JIS X 0201 leaves control functions to ISO/IEC 6429), a stated choice of this
  profile, not of the table.
* `Profile.windows31j`, Microsoft code page 932 (`Windows-31J` in the IANA registry): Microsoft's
  `CP932.TXT`. `00..7F` is ASCII (`5C` is `\`), lead bytes run to `FC`, and NEC row 13 (`87xx`),
  the NEC-selected IBM extensions (`ED`, `EE`) and the IBM extensions (`FA..FC`) are defined.
  `80`, `A0` and `FD..FF` are undefined, and so is the user-defined area `F040..F9FC`, which
  the table does not map.
* `Profile.whatwg`, the WHATWG Encoding Standard's Shift_JIS decoder (§13.3.1) in fatal mode:
  `index-jis0208`, which agrees with `CP932.TXT` on every pointer (checked by the generator),
  plus `80 ↦ U+0080` and the user-defined area mapped to the Private Use Area
  (pointers 8836..10715 ↦ `U+E000..U+E757`).

The profiles disagree, e.g., on `5C`, `7E`, `80`, `815F`, `8160` (WAVE DASH `U+301C` against
FULLWIDTH TILDE `U+FF5E`), `8740` (NEC row 13) and `F040` (user-defined).

Decoding is strict in every profile: a lead byte must be followed by a trail byte in range, and
the pair must be assigned; an undefined single byte, an unassigned pair, an invalid trail byte
or a truncated sequence makes the whole decode `none`.

Lemmas: `Silmaril.Formats.Charsets.ShiftJis.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.ShiftJis

open Silmaril.Formats.Charsets

/-- A Shift_JIS decoding profile. -/
inductive Profile where
  | jisX0208 | windows31j | whatwg
  deriving DecidableEq, Repr

/-- Lay out pointer runs as a table of `11280` pointers (lead bytes `81..9F`, `E0..FC`). -/
def buildTable (runs : List (Nat × String)) : Array Nat :=
  runs.foldl (fun a r => (r.2.toList.zipIdx).foldl
    (fun a ci => a.setIfInBounds (r.1 + ci.2) ci.1.toNat) a) (Array.replicate 11280 undef)

/-- The JIS X 0208 table of `SHIFTJIS.TXT`. -/
def jisX0208Table : Array Nat := buildTable Mapping.jisX0208Runs

/-- The double-byte table of `CP932.TXT`. -/
def windows31jTable : Array Nat := buildTable Mapping.windows31jRuns

/-- The WHATWG index jis0208. -/
def whatwgTable : Array Nat := buildTable Mapping.whatwgRuns

namespace Profile

/-- The charset name. -/
def name : Profile → String
  | jisX0208 => "Shift_JIS (JIS X 0208:1997 Annex 1)"
  | windows31j => "Windows-31J"
  | whatwg => "Shift_JIS (WHATWG)"

/-- The source of the double-byte table. -/
def source : Profile → Source
  | jisX0208 => Mapping.jisX0208Source
  | windows31j => Mapping.windows31jSource
  | whatwg => Mapping.whatwgSource

/-- A lead byte: `81..9F`, then `E0..EF` (standard) or `E0..FC`. -/
def isLead (p : Profile) (b : UInt8) : Bool :=
  (0x81 ≤ b && b ≤ 0x9F) || (0xE0 ≤ b && b ≤ (if p = jisX0208 then 0xEF else 0xFC))

/-- The character of a single byte that is not a lead byte. -/
def single : Profile → UInt8 → Option Char
  | jisX0208, b =>
    if b = 0x5C then some '¥' else if b = 0x7E then some '‾'
    else if b < 0x80 then some (Char.ofNat b.toNat)
    else if 0xA1 ≤ b ∧ b ≤ 0xDF then some (Char.ofNat (0xFF61 + b.toNat - 0xA1)) else none
  | windows31j, b =>
    if b < 0x80 then some (Char.ofNat b.toNat)
    else if 0xA1 ≤ b ∧ b ≤ 0xDF then some (Char.ofNat (0xFF61 + b.toNat - 0xA1)) else none
  | whatwg, b =>
    if b ≤ 0x80 then some (Char.ofNat b.toNat)
    else if 0xA1 ≤ b ∧ b ≤ 0xDF then some (Char.ofNat (0xFF61 + b.toNat - 0xA1)) else none

/-- The character at a pointer. -/
def double : Profile → Nat → Option Char
  | jisX0208, i => scalar? (jisX0208Table.getD i undef)
  | windows31j, i => scalar? (windows31jTable.getD i undef)
  | whatwg, i =>
    if 8836 ≤ i ∧ i ≤ 10715 then scalar? (0xE000 + i - 8836) else scalar? (whatwgTable.getD i undef)

end Profile

/-- The pointer of a lead and trail byte, if the trail byte is in `40..7E` or `80..FC`
(Encoding Standard §13.3.1 step 5; JIS X 0208 Annex 1). -/
def pointer? (lead trail : UInt8) : Option Nat :=
  if (0x40 ≤ trail ∧ trail ≤ 0x7E) ∨ (0x80 ≤ trail ∧ trail ≤ 0xFC) then
    let offset := if lead < 0xA0 then 0x81 else 0xC1
    let trailOffset := if trail < 0x7F then 0x40 else 0x41
    some ((lead.toNat - offset) * 188 + trail.toNat - trailOffset)
  else none

/-- Read one Shift_JIS character. -/
def next (p : Profile) : List UInt8 → Option (Char × List UInt8)
  | [] => none
  | b :: rest =>
    if p.isLead b then
      match rest with
      | [] => none
      | t :: rest' => ((pointer? b t).bind p.double).map (·, rest')
    else (p.single b).map (·, rest)

theorem next_length (p : Profile) {bs : List UInt8} {c : Char} {rest : List UInt8}
    (h : next p bs = some (c, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => exact nomatch h
  | cons b bs =>
    simp only [next] at h
    split at h
    · cases bs with
      | nil => simp at h
      | cons t bs =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h
        simp only [List.length_cons]; omega
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      simp

/-- The strict decoder of a profile. -/
def decoder (p : Profile) : CodewordDecoder where
  name := p.name
  next := next p
  next_lt := next_length p

/-- Decode a whole text. -/
def decode (p : Profile) (bs : List UInt8) : Option String := (decoder p).decode bs

/-- Decode exactly one codeword (one byte, or a lead and a trail byte). -/
def codeword (p : Profile) (w : List UInt8) : Option Char := (decoder p).codeword w

/-- Every one- and two-byte sequence, in increasing order of value: the candidate codewords. -/
def candidates : List (List UInt8) :=
  (List.range 256).map (fun i => [i.toUInt8]) ++
    (List.range 65536).map fun i => [(i / 256).toUInt8, (i % 256).toUInt8]

end Silmaril.Formats.Charsets.ShiftJis

end
