module

public import Silmaril.Formats.Unicode.CodePoint.Defs
public import Silmaril.Formats.Utf16.Defs

/-!
# UTF-16 and WTF-16 as variable-width codes on code points

UTF-16 factors as `Char → Nat → List UInt16`: the encoding form of §3.9 (D91, Table 3-5) writes
a number below `10000` as one 16-bit code unit and a number in `10000..10FFFF` as a surrogate
pair `D800 + (v - 10000) / 400`, `DC00 + (v - 10000) % 400`.

* `encodeNat`, `encodeCP`, `encode`: the encoding form on any code point. A surrogate code point
  `D800..DFFF` becomes the single code unit of the same value: this is how *potentially
  ill-formed* UTF-16 (WTF-16) carries lone surrogates.
* `encodeChar`, `encodeChars`: **strict** UTF-16 of scalar values (equal to
  `Silmaril.Formats.Utf16.encodeChar`).
* `toCodePoints`: the code points of an *arbitrary* code-unit sequence (WTF-8 spec §4.2,
  "decode from potentially ill-formed UTF-16"): a high surrogate immediately followed by a low surrogate is one supplementary code
  point; every other unit, lone surrogates included, is the code point of its value. It is total
  and loses nothing (`encode ∘ toCodePoints = id`).
* `decodeOne`: one strict UTF-16 codeword at the head of a code-unit stream; `decode?`: a whole
  code-unit sequence as strict UTF-16, the scalar-only projection `toScalars?` of `toCodePoints`
  (any lone surrogate fails).
* Bytes reuse `Silmaril.Formats.Utf16.Endian`, `serialize` and `units` (UTF-16BE/UTF-16LE,
  §3.10 D96–D97). `decodeBytes e` is the explicit-endian scheme, in which an initial
  `FE FF`/`FF FE` is the character `U+FEFF`/`U+FFFE` and is kept. `decodeScheme` is the UTF-16
  encoding scheme (D98): an initial byte-order mark `FE FF` (big-endian) or `FF FE`
  (little-endian) is removed and selects the byte order; without one, and absent a higher-level
  protocol, the text is big-endian (D98; also RFC 2781 §4.3).
  `encodeSchemeBOM e` writes the mark; `encodeBytes .big` without a mark is read back
  correctly exactly when the text does not start with `U+FEFF` or `U+FFFE`
  (`Silmaril.Formats.Unicode.UTF16.Thms`).

## WTF-16

`WTF16` is the "16-bit code units, possibly ill-formed" representation used by JavaScript
strings, Windows file names and Java: any `List UInt16`. Its code-point view `toCodePoints` is
pair-free (`PairFree`): a surrogate pair always reads as the supplementary code point it encodes.
So `toCodePoints` is a bijection between all code-unit lists and the pair-free code-point lists,
with inverse `encode`; on a code-point list with an adjacent high/low surrogate, `encode` is not
injective (`D800` then `DC00` and `U+10000` give the same units).

References (`references.bib`): `unicode-16-ch03` (§3.8 D75, §3.9 D91, Table 3-5, §3.10
D96–D98), `rfc2781`, `wtf8-spec` (§4).  Lemmas: `Silmaril.Formats.Unicode.UTF16.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.UTF16

open Silmaril.Formats.Utf16 (Endian serialize units)

/-- The UTF-16 encoding form of a number below `110000` (§3.9 D91, Table 3-5). Values below
`10000`, surrogates included, are a single code unit. -/
def encodeNat (v : Nat) : List UInt16 :=
  if v < 0x10000 then [UInt16.ofNat v]
  else [UInt16.ofNat (0xD800 + (v - 0x10000) / 0x400),
    UInt16.ofNat (0xDC00 + (v - 0x10000) % 0x400)]

/-- The code units of one code point (a lone surrogate is one unit). -/
def encodeCP (cp : CodePoint) : List UInt16 := encodeNat cp.val

/-- The code units of a code-point string: generalized (WTF-16) UTF-16. -/
def encode (cps : List CodePoint) : List UInt16 := cps.flatMap encodeCP

/-- Strict UTF-16 of one scalar value: `encodeNat ∘ Char.toNat`. -/
def encodeChar (c : Char) : List UInt16 := encodeNat c.toNat

/-- Strict UTF-16 of a scalar-value string. -/
def encodeChars (cs : List Char) : List UInt16 := cs.flatMap encodeChar

/-- The code point of a single code unit (its value). -/
def unitCP (u : UInt16) : CodePoint := ⟨u.toNat, Nat.lt_trans u.toNat_lt (by decide)⟩

/-- The code points of an arbitrary code-unit sequence: surrogate pairs combine, every other
unit (lone surrogates included) stands for itself. -/
def toCodePoints : List UInt16 → List CodePoint
  | [] => []
  | [u] => [unitCP u]
  | u :: v :: us =>
    if h : IsHighSurrogate u.toNat ∧ IsLowSurrogate v.toNat then
      ⟨supplementary u.toNat v.toNat, by
        unfold IsHighSurrogate IsLowSurrogate at h; unfold supplementary; omega⟩ ::
        toCodePoints us
    else unitCP u :: toCodePoints (v :: us)

/-- One strict UTF-16 codeword at the head of a code-unit stream, and the rest. -/
def decodeOne : List UInt16 → Option (Char × List UInt16)
  | [] => none
  | u :: r =>
    if IsHighSurrogate u.toNat then
      match r with
      | v :: r' =>
        if IsLowSurrogate v.toNat then some (Char.ofNat (supplementary u.toNat v.toNat), r')
        else none
      | [] => none
    else if IsLowSurrogate u.toNat then none
    else some (Char.ofNat u.toNat, r)

/-- A whole code-unit sequence as strict UTF-16: `none` on any lone surrogate. -/
def decode? (us : List UInt16) : Option (List Char) := toScalars? (toCodePoints us)

/-! ## Bytes (§3.10) -/

/-- Strict UTF-16BE (`.big`) or UTF-16LE (`.little`) bytes of a scalar-value string. -/
def encodeBytes (e : Endian) (cs : List Char) : List UInt8 := serialize e (encodeChars cs)

/-- Strict UTF-16BE or UTF-16LE decoding: an initial `FE FF`/`FF FE` is text, not a mark. -/
def decodeBytes (e : Endian) (bs : List UInt8) : Option (List Char) :=
  (units e bs).bind decode?

/-- The byte-order mark `U+FEFF` in the given byte order. -/
def bom : Endian → List UInt8
  | .big => [0xFE, 0xFF]
  | .little => [0xFF, 0xFE]

/-- The UTF-16 encoding scheme with a byte-order mark. -/
def encodeSchemeBOM (e : Endian) (cs : List Char) : List UInt8 := bom e ++ encodeBytes e cs

/-- The UTF-16 encoding scheme (D98): a leading byte-order mark selects the byte order and is
not part of the text; without one the text is big-endian. -/
def decodeScheme (bs : List UInt8) : Option (List Char) :=
  if bs.take 2 = bom .big then decodeBytes .big (bs.drop 2)
  else if bs.take 2 = bom .little then decodeBytes .little (bs.drop 2)
  else decodeBytes .big bs

end Silmaril.Formats.Unicode.UTF16

end
