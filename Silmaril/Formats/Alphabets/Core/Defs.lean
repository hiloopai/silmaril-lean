module

public import Silmaril.Formats.TextDecoder.Char.Defs
public import Silmaril.Formats.TextDecoder.String.Defs
public import Silmaril.Formats.TextDecoder.Coverage.Defs

/-!
# Ordered alphabets

The alphabet catalog uses two kinds of alphabet.

* `Ordered`: a duplicate-free list of Unicode scalar values (`Char`). The position of a
  symbol is its value. Radix digit tables, the English letters and the kana and abjad
  inventories are ordered alphabets. Padding such as `'='` is never a digit. A radix
  profile that pads keeps the pad character outside its `Ordered` digits.
* `Graphemic`: a duplicate-free list of nonempty strings. One item can be one scalar
  value (`"é"`), a digraph or trigraph (`"ch"`, `"dzs"`), or a base letter with
  combining marks (`"V̰"`). CLDR exemplar sets and phonetic symbol inventories with
  diacritic sequences are graphemic.

Both kinds are objects of the decoder categories of `Silmaril.Formats.TextDecoder`:

| object | category | source | decoding |
|--------|----------|--------|----------|
| `Ordered.toInj` | `InjCharDecoder` | `Fin A.size` | the symbol at a position |
| `Ordered.toPChar` | `PCharDecoder` | `Fin A.size` | `some` of that symbol |
| `Ordered.valueDec` | `Decoder (Option ℕ)` | `Char` | the position of a symbol |
| `Graphemic.toInj` | `InjDecoder String` | `Fin A.size` | the item at a position |

A morphism between these objects renames positions (`Thms`). `Ordered.sub` and
`Graphemic.sub` give the renaming for an inclusion of inventories, and `Ordered.prefixHom`
gives `Fin.castLE` when one table extends another.

`Graphemic.segment?` splits text into items by taking the longest matching item at each
step. Greedy longest match is a convention: CLDR does not specify a segmentation, and a
language can read the same letters as one digraph or as two letters (Hungarian
`"dzs"`, Welsh `"ng"`).
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets

open Silmaril.Formats.TextDecoder

/-! ## Ordered alphabets of scalar values -/

/-- A duplicate-free ordered list of Unicode scalar values. -/
structure Ordered where
  /-- The symbols, in alphabet order. -/
  symbols : List Char
  /-- No symbol appears twice. -/
  nodup : symbols.Nodup

namespace Ordered

variable (A : Ordered)

/-- The number of symbols. -/
def size : Nat := A.symbols.length

/-- The symbol at a position. -/
def get (i : Fin A.size) : Char := A.symbols.get i

/-- The position of a symbol, or `none` for a character outside the alphabet. -/
def index? (c : Char) : Option (Fin A.size) :=
  (List.finRange A.size).find? (fun i => A.get i == c)

/-- Executable membership. -/
def mem (c : Char) : Bool := A.symbols.contains c

/-- Every character of the text belongs to the alphabet. -/
def covers (s : String) : Bool := s.toList.all A.mem

/-- Every Unicode scalar value with code point in `[lo, hi]` belongs to the alphabet.
Surrogates are not scalar values and are skipped. -/
def coversRange (lo hi : Nat) : Bool :=
  (List.range' lo (hi + 1 - lo)).all fun n => !n.isValidChar || A.mem (Char.ofNat n)

/-- The positions of the characters of a text, or `none` if one is outside the alphabet. -/
def decode? (s : String) : Option (List (Fin A.size)) := s.toList.mapM A.index?

/-- The text spelled by a list of positions. -/
def encode (l : List (Fin A.size)) : String := String.ofList (l.map A.get)

/-- An alphabet from a list whose duplicate-freedom is checked by evaluation. -/
def ofList (l : List Char) (h : l.Nodup := by decide +kernel) : Ordered := ⟨l, h⟩

/-- An alphabet from the characters of a string. -/
def ofString (s : String) (h : s.toList.Nodup := by decide +kernel) : Ordered := ⟨s.toList, h⟩

/-- The scalar values with consecutive code points `lo, lo + 1, …, lo + n - 1`.
The caller checks that each is a scalar value. -/
def codeRange (lo n : Nat) (h : ((List.range' lo n).map Char.ofNat).Nodup := by decide +kernel) :
    Ordered :=
  ⟨(List.range' lo n).map Char.ofNat, h⟩

/-- The concatenation of two disjoint alphabets, the first before the second. -/
def append (B : Ordered) (h : (A.symbols ++ B.symbols).Nodup := by decide +kernel) : Ordered :=
  ⟨A.symbols ++ B.symbols, h⟩

/-- The alphabet with each symbol mapped by `f`, for example a case mapping. -/
def map (f : Char → Char) (h : (A.symbols.map f).Nodup := by decide +kernel) : Ordered :=
  ⟨A.symbols.map f, h⟩

/-- Every symbol of `A` is a symbol of `B`. -/
def Sub (B : Ordered) : Prop := ∀ c ∈ A.symbols, c ∈ B.symbols

instance (B : Ordered) : Decidable (A.Sub B) :=
  inferInstanceAs (Decidable (∀ c ∈ A.symbols, c ∈ B.symbols))

/-! ### As objects of the decoder categories -/

/-- The total character decoder that reads a position as its symbol. -/
def toCharDecoder : CharDecoder := ⟨Fin A.size, A.get⟩

/-- The same decoder as a partial character decoder (`totalToPartial`). -/
def toPChar : PCharDecoder := totalToPartial.obj A.toCharDecoder

/-- The decoder from characters to positions: the digit-value map of a radix
alphabet. -/
def valueDec : Decoder (Option Nat) := ⟨Char, fun c => (A.index? c).map Fin.val⟩

end Ordered

/-! ## Graphemic alphabets -/

/-- A duplicate-free ordered list of nonempty strings. -/
structure Graphemic where
  /-- The items, in alphabet order. -/
  items : List String
  /-- No item appears twice. -/
  nodup : items.Nodup
  /-- No item is empty. -/
  nonempty : items.all (· ≠ "") = true

namespace Graphemic

variable (A : Graphemic)

/-- The number of items. -/
def size : Nat := A.items.length

/-- The item at a position. -/
def get (i : Fin A.size) : String := A.items.get i

/-- The position of an item. -/
def index? (s : String) : Option (Fin A.size) :=
  (List.finRange A.size).find? (fun i => A.get i == s)

/-- Executable membership of a whole item. -/
def mem (s : String) : Bool := A.items.contains s

/-- The items that are one scalar value. -/
def singles : List Char := A.items.filterMap fun s =>
  match s.toList with
  | [c] => some c
  | _ => none

/-- The items of two or more scalar values: digraphs, trigraphs and letters with
combining marks. -/
def sequences : List String := A.items.filter fun s => 2 ≤ s.length

/-- Every scalar value occurring in some item. -/
def chars : List Char := (A.items.flatMap String.toList).dedup

/-- An ordered alphabet as a graphemic one, each symbol a one-character item. -/
def ofOrdered (O : Ordered) : Graphemic where
  items := O.symbols.map Char.toString
  nodup := List.pairwise_map.mpr
    (O.nodup.imp fun h e => h (by simpa using congrArg String.toList e))
  nonempty := by simp [Char.toString]

/-- A graphemic alphabet from a list checked by evaluation. -/
def ofList (l : List String) (h : l.Nodup := by decide +kernel)
    (hne : l.all (· ≠ "") = true := by decide +kernel) : Graphemic := ⟨l, h, hne⟩

/-- Every item of `A` is an item of `B`. -/
def Sub (B : Graphemic) : Prop := ∀ s ∈ A.items, s ∈ B.items

instance (B : Graphemic) : Decidable (A.Sub B) :=
  inferInstanceAs (Decidable (∀ s ∈ A.items, s ∈ B.items))

/-- The longest item that is a prefix of `cs`, the first in alphabet order among the
longest. -/
def longest? (cs : List Char) : Option (Fin A.size) :=
  (List.finRange A.size).foldl (fun best i =>
    if (A.get i).toList.isPrefixOf cs then
      match best with
      | none => some i
      | some j => if (A.get j).length < (A.get i).length then some i else some j
    else best) none

/-- Greedy longest-match segmentation with explicit fuel. -/
def segmentAux : Nat → List Char → Option (List (Fin A.size))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, cs@(_ :: _) => do
    let i ← A.longest? cs
    let rest ← segmentAux fuel (cs.drop (A.get i).length)
    pure (i :: rest)

/-- Split a text into items, taking the longest matching item at each step. `none`
when no item matches at some position. -/
def segment? (s : String) : Option (List (Fin A.size)) := A.segmentAux s.length s.toList

/-- The text spelled by a list of items. -/
def spell (l : List (Fin A.size)) : String :=
  String.ofList (l.flatMap fun i => (A.get i).toList)

/-- Every character of the text is covered by the greedy segmentation. -/
def covers (s : String) : Bool := (A.segment? s).isSome

/-- The total string decoder that reads a position as its item. -/
def toStrDecoder : StrDecoder := ⟨Fin A.size, A.get⟩

end Graphemic

end Silmaril.Formats.Alphabets
