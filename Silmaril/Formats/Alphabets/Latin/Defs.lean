module

public import Silmaril.Formats.Alphabets.Core.Defs
public import Silmaril.Formats.Grammar.Alphabet.Defs
public import Mathlib.Data.Fintype.EquivFin

/-!
# The ISO basic Latin alphabet, digits and alphanumerics

The 26 letters `A`–`Z` are the inductive type `Letter`. Its constructor order is the
alphabet order. Each letter has one uppercase and one lowercase spelling in the Unicode
Basic Latin block (`U+0041`–`U+005A` and `U+0061`–`U+007A`), which are the ASCII
letters of RFC 20 §2 and ISO/IEC 646 IRV.

`Letter` is the same carrier as `Grammar.Alphabet.CaselessLatin = Fin 26` through
`Letter.equivFin`. The ordered alphabets below give the usual spellings. Each is listed
in code-point order, which for these sets is also the conventional order.

| alphabet | symbols | size |
|----------|---------|------|
| `upper` | `A`–`Z` | 26 |
| `lower` | `a`–`z` | 26 |
| `cased` | `A`–`Z a`–`z` | 52 |
| `binary` | `0 1` | 2 |
| `octal` | `0`–`7` | 8 |
| `decimal` | `0`–`9` | 10 |
| `hexUpper`, `hexLower` | `0`–`9 A`–`F`, `0`–`9 a`–`f` | 16 |
| `alnumUpper`, `alnumLower` | `0`–`9 A`–`Z`, `0`–`9 a`–`z` | 36 |
| `alnum` | `0`–`9 A`–`Z a`–`z` | 62 |

English needs no source beyond this block. The CLDR English exemplar set
(`European.en`) is the lowercase letters, and `Thms` proves it equal to `lower`.
Accented spellings in English loanwords, such as `é` in "café", are only in CLDR's
auxiliary set.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Latin

/-- The 26 letters of the ISO basic Latin alphabet, in alphabet order. -/
inductive Letter where
  | A | B | C | D | E | F | G | H | I | J | K | L | M
  | N | O | P | Q | R | S | T | U | V | W | X | Y | Z
  deriving DecidableEq, Repr, Inhabited

namespace Letter

/-- All letters, in order. -/
def all : List Letter := [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V,
  W, X, Y, Z]

/-- The position of a letter in the alphabet, `A = 0`. -/
def toFin : Letter → Fin 26
  | A => 0 | B => 1 | C => 2 | D => 3 | E => 4 | F => 5 | G => 6 | H => 7 | I => 8
  | J => 9 | K => 10 | L => 11 | M => 12 | N => 13 | O => 14 | P => 15 | Q => 16
  | R => 17 | S => 18 | T => 19 | U => 20 | V => 21 | W => 22 | X => 23 | Y => 24
  | Z => 25

/-- The letter at a position. -/
def ofFin (i : Fin 26) : Letter := all[i.val]'(by simp [all])

/-- Letters and positions correspond. -/
def equivFin : Letter ≃ Fin 26 where
  toFun := toFin
  invFun := ofFin
  left_inv l := by cases l <;> rfl
  right_inv := by decide

instance : Fintype Letter := Fintype.ofEquiv (Fin 26) equivFin.symm

/-- The letter as a caseless letter of `Grammar.Alphabet` (the same position). -/
def toCaseless (l : Letter) : Grammar.Alphabet.CaselessLatin := l.toFin

/-- The uppercase spelling, `U+0041`–`U+005A`. -/
def upper (l : Letter) : Char := Char.ofNat (0x41 + l.toFin.val)

/-- The lowercase spelling, `U+0061`–`U+007A`. -/
def lower (l : Letter) : Char := Char.ofNat (0x61 + l.toFin.val)

/-- The letter spelled by a character in either case. -/
def ofChar? (c : Char) : Option Letter :=
  (Grammar.Alphabet.CasedLatin.ofChar? c).map fun l => ofFin l.fold

end Letter

/-! ## Ordered alphabets -/

/-- `A`–`Z`. -/
def upper : Ordered := Ordered.codeRange 0x41 26

/-- `a`–`z`. -/
def lower : Ordered := Ordered.codeRange 0x61 26

/-- `A`–`Z` followed by `a`–`z`, in code-point order. -/
def cased : Ordered := upper.append lower

/-- `0 1`. -/
def binary : Ordered := Ordered.codeRange 0x30 2

/-- `0`–`7`. -/
def octal : Ordered := Ordered.codeRange 0x30 8

/-- `0`–`9`. -/
def decimal : Ordered := Ordered.codeRange 0x30 10

/-- `0`–`9 A`–`F`: the base16 digits of RFC 4648 §8. -/
def hexUpper : Ordered := decimal.append (Ordered.codeRange 0x41 6)

/-- `0`–`9 a`–`f`. -/
def hexLower : Ordered := decimal.append (Ordered.codeRange 0x61 6)

/-- `0`–`9 A`–`Z`: base36 digits, uppercase. -/
def alnumUpper : Ordered := decimal.append upper

/-- `0`–`9 a`–`z`: base36 digits, lowercase. -/
def alnumLower : Ordered := decimal.append lower

/-- `0`–`9 A`–`Z a`–`z`: the ASCII alphanumerics in code-point order (base62). -/
def alnum : Ordered := decimal.append cased

end Silmaril.Formats.Alphabets.Latin
