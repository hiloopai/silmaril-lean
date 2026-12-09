module

public import Silmaril.Formats.Unicode.UTF8.Defs
public import Silmaril.Formats.Unicode.UTF16.Defs

/-!
# WTF-8

WTF-8 ("Wobbly Transformation Format, 8-bit") represents *potentially ill-formed UTF-16* (any
sequence of 16-bit code units, `List UInt16`) as bytes, losslessly. It is the generalized UTF-8
(`Silmaril.Formats.Unicode.UTF8.encode`, surrogate code points allowed) of a code-point string
with one extra constraint: **no high-surrogate code point is immediately followed by a
low-surrogate code point** (`PairFree`). Such a pair must be written as the four-byte encoding
of the supplementary code point it stands for, so each WTF-16 string has exactly one WTF-8
form.

* `encode`: the bytes of a code-point string (meaningful as WTF-8 when it is `PairFree`).
* `IsWellFormed`, `decode?`: the WTF-8 byte strings and their (pair-free) code points.
  In byte terms, a WTF-8 string is a generalized UTF-8 string that does not contain
  `ED A0..AF 80..BF ED B0..BF 80..BF` (an encoded high surrogate followed by an encoded low one).
* `ofWTF16`, `toWTF16?`: the bijection with WTF-16 (all `List UInt16`, spec §6.3), through
  `UTF16.toCodePoints` (pairs combine, lone surrogates stay) and `UTF16.encode`.
* Scalar-only projections, named separately (spec §6.4): `toScalars?` (strict, `none` if any
  surrogate is present; equal to strict UTF-8 decoding) and `toScalarsLossy` (each surrogate
  becomes `U+FFFD`).
* `concat`: concatenation of WTF-8 strings. Byte concatenation is *not* closed on WTF-8 (a
  string ending in an encoded high surrogate followed by one starting with an encoded low
  surrogate gives a forbidden pair); `concat` is concatenation of the WTF-16 strings, which
  joins such a pair into one four-byte code point, as the specification requires (§6.5).

The spec's encoder from arbitrary code points (§6.1) first joins adjacent surrogate pairs; on a
pair-free list it is `encode`; that it equals `ofWTF16 ∘ UTF16.encode` in general (the spec's note)
is not formalized here.

The specification (`wtf8-spec`) is maintained by Simon Sapin; the pinned revision and the
section names cited here are in `docs/formats/unicode-encodings.md`. Lemmas:
`Silmaril.Formats.Unicode.WTF8.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.WTF8

/-- The WTF-8 bytes of a code-point string: its generalized UTF-8. -/
def encode (cps : List CodePoint) : List UInt8 := UTF8.encode cps

/-- A byte string is well-formed WTF-8: the generalized UTF-8 of a pair-free code-point
string. -/
def IsWellFormed (bs : List UInt8) : Prop := ∃ cps, PairFree cps ∧ bs = encode cps

/-- The code points of a WTF-8 string; `none` unless it is well-formed. -/
def decode? (bs : List UInt8) : Option (List CodePoint) :=
  match UTF8.decode bs with
  | some cps => if pairFree cps then some cps else none
  | none => none

/-- The executable well-formedness check. -/
def isWellFormed (bs : List UInt8) : Bool := (decode? bs).isSome

/-- WTF-16 to WTF-8 (spec §6.3). Total and lossless. -/
def ofWTF16 (us : List UInt16) : List UInt8 := encode (UTF16.toCodePoints us)

/-- WTF-8 to WTF-16 (spec §6.3); `none` unless the input is well-formed WTF-8. -/
def toWTF16? (bs : List UInt8) : Option (List UInt16) := (decode? bs).map UTF16.encode

/-- The exact scalar-only projection: the scalar values of a WTF-8 string with no surrogate code
points (i.e. a UTF-8 string), `none` otherwise. -/
def toScalars? (bs : List UInt8) : Option (List Char) := (decode? bs).bind Unicode.toScalars?

/-- The lossy scalar-only projection: every surrogate code point becomes `U+FFFD`. -/
def toScalarsLossy (bs : List UInt8) : Option (List Char) :=
  (decode? bs).map Unicode.toScalarsLossy

/-- Concatenation of WTF-8 strings (spec §6.5, the note): concatenate the WTF-16 strings and
re-encode, which joins a trailing high surrogate and a leading low surrogate into one
supplementary code point. `none` unless both inputs are well-formed. -/
def concat (a b : List UInt8) : Option (List UInt8) := do
  let x ← toWTF16? a
  let y ← toWTF16? b
  pure (ofWTF16 (x ++ y))

end Silmaril.Formats.Unicode.WTF8

end
