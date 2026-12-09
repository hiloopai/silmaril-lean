module

public import Init

/-!
# Unicode code points, surrogates and scalar values

The codespace of the Unicode Standard (§3.4 D9–D10) is the integers `0..10FFFF`; the
*surrogate code points* are the high-surrogate code points `D800..DBFF` (§3.8 D71) and the
low-surrogate code points `DC00..DFFF` (D73), and the *Unicode scalar values* are the code
points that are not surrogates (§3.9 D76).

Lean's `Char` is exactly a scalar value (`Char.valid : c.val.isValidChar`, i.e. `< D800` or
`DFFF < · < 110000`): a lone surrogate is **not** a `Char`. Encodings that must preserve lone
surrogates (WTF-8, WTF-16, the generalized UTF-8 underneath WTF-8) therefore work on
`CodePoint`, a natural number below `110000`, and the scalar-only view is a separately named,
partial (`toScalars?`) or lossy (`toScalarsLossy`) projection.

* `CodePoint`: a code point; `CodePoint.ofChar` embeds scalar values; `CodePoint.toChar?` is its
  partial inverse, `none` exactly on surrogates.
* `IsSurrogate`, `IsHighSurrogate`, `IsLowSurrogate` on `Nat`, with `Bool` checks.
* `pairFree`: no high-surrogate code point is immediately followed by a low-surrogate code
  point. This is the extra adjacency constraint of WTF-8 (WTF-8 spec §6: a pair would have to
  be spelled as the supplementary code point it stands for) and holds of every list of scalar
  values.
* `supplementary hi lo`: the code point a surrogate pair stands for (§3.8 D75, Table 3-5).

References (`references.bib`): `unicode-16-ch03` (§3.4, §3.8, §3.9), `wtf8-spec`. Lemmas:
`Silmaril.Formats.Unicode.CodePoint.Thms`. Notes: `docs/formats/unicode-encodings.md`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode

/-- A surrogate code point or code unit value, `D800..DFFF` (§3.8 D71–D74). -/
def IsSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDFFF

/-- A high-surrogate (leading) value, `D800..DBFF` (§3.8 D71, D72). -/
def IsHighSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDBFF

/-- A low-surrogate (trailing) value, `DC00..DFFF` (§3.8 D73, D74). -/
def IsLowSurrogate (n : Nat) : Prop := 0xDC00 ≤ n ∧ n ≤ 0xDFFF

instance (n : Nat) : Decidable (IsSurrogate n) := by unfold IsSurrogate; infer_instance
instance (n : Nat) : Decidable (IsHighSurrogate n) := by unfold IsHighSurrogate; infer_instance
instance (n : Nat) : Decidable (IsLowSurrogate n) := by unfold IsLowSurrogate; infer_instance

/-- A Unicode scalar value as a number: a code point that is not a surrogate (§3.9 D76).
This is Lean core's `Nat.isValidChar`. -/
def IsScalar (n : Nat) : Prop := n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)

instance (n : Nat) : Decidable (IsScalar n) := by unfold IsScalar; infer_instance

/-- The code point a surrogate pair `hi lo` stands for (§3.8 D75):
`10000 + (hi - D800) * 400 + (lo - DC00)` (hexadecimal). -/
def supplementary (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

/-- A Unicode code point, `0..10FFFF` (§3.4 D9–D10), surrogates included. -/
structure CodePoint where
  /-- The code point as a number. -/
  val : Nat
  /-- The codespace bound. -/
  lt : val < 0x110000
  deriving DecidableEq, Repr

namespace CodePoint

/-- The code point of a scalar value. -/
def ofChar (c : Char) : CodePoint := ⟨c.toNat, by
  have := c.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at this
  simp only [Char.toNat]; omega⟩

/-- A code point is a surrogate. -/
def IsSurrogate (cp : CodePoint) : Prop := Unicode.IsSurrogate cp.val

instance (cp : CodePoint) : Decidable cp.IsSurrogate := by unfold IsSurrogate; infer_instance

/-- The scalar value of a code point, `none` exactly on surrogates. -/
def toChar? (cp : CodePoint) : Option Char :=
  if Unicode.IsSurrogate cp.val then none else some (Char.ofNat cp.val)

/-- The scalar value of a code point, with every surrogate replaced by `U+FFFD` REPLACEMENT
CHARACTER. This is lossy; `toChar?` is the exact partial projection. -/
def toCharLossy (cp : CodePoint) : Char := (toChar? cp).getD '�'

end CodePoint

/-- The scalar values of a code-point list, `none` if any is a surrogate. -/
def toScalars? (cps : List CodePoint) : Option (List Char) := cps.mapM CodePoint.toChar?

/-- The scalar-only projection that replaces every surrogate by `U+FFFD`. Not injective:
`toScalars?` is the exact projection, defined on surrogate-free lists. -/
def toScalarsLossy (cps : List CodePoint) : List Char := cps.map CodePoint.toCharLossy

/-- `pairFree cps`: no high-surrogate code point is immediately followed by a low-surrogate code
point. The well-formedness condition on the code points of WTF-8 (WTF-8 spec §6: a WTF-8
string never contains a surrogate code point pair). -/
def pairFree : List CodePoint → Bool
  | [] => true
  | [_] => true
  | a :: b :: cps =>
    !(decide (IsHighSurrogate a.val) && decide (IsLowSurrogate b.val)) && pairFree (b :: cps)

/-- `pairFree` as a proposition. -/
def PairFree (cps : List CodePoint) : Prop := pairFree cps = true

instance (cps : List CodePoint) : Decidable (PairFree cps) := by unfold PairFree; infer_instance

end Silmaril.Formats.Unicode

end
