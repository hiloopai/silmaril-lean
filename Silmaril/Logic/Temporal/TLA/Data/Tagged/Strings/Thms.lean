module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Strings.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Strings

/-! # `STRING = Seq(Char)` laws

The membership bridge `SetData.mem_strings` is exact in both directions: a
value is in `Seq(Char)` precisely when it is the decoded string of a literal
whose characters are all in the repertoire. -/

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Repertoire

/-- The book's repertoire has 98 distinct characters. -/
theorem bookAscii_length : bookAscii.length = 98 := by decide

theorem bookAscii_nodup : bookAscii.Nodup := by decide

/-- The printed symbol list has no `!`, and non-ASCII characters are absent. -/
theorem bang_not_mem_bookAscii : '!' ∉ bookAscii := by decide

theorem firstOutside_eq_none {r : Repertoire} {s : String} :
    r.firstOutside s = none ↔ ∀ c ∈ s.toList, c ∈ r :=
  StringProofs.firstOutsideFrom_eq_none

/-- A reported position holds the reported character, which is outside the repertoire. -/
theorem firstOutside_eq_some {r : Repertoire} {s : String} {i : Nat} {c : Char}
    (h : r.firstOutside s = some (i, c)) : s.toList[i]? = some c ∧ c ∉ r := by
  simpa using (StringProofs.firstOutsideFrom_eq_some h).2

end Repertoire

theorem SetData.mem_characters {r : Repertoire} {v : Value.{u}} :
    (characters r).mem v ↔ ∃ c ∈ r, Value.character c = v :=
  StringProofs.mem_characters

@[simp] theorem SetData.character_mem_characters {r : Repertoire} {c : Char} :
    (characters r).mem (Value.character.{u} c) ↔ c ∈ r := by
  simp [mem_characters, Value.character_injective.eq_iff]

/-- Every member of `Seq(Char)` is the decoded string of an admitted literal. -/
theorem SetData.mem_strings {r : Repertoire} {v : Value.{u}} :
    (strings r).mem v ↔ ∃ s : String, Value.string s = v ∧ ∀ c ∈ s.toList, c ∈ r :=
  StringProofs.mem_strings

/-- A decoded string is in `Seq(Char)` exactly when all its characters are in the repertoire. -/
@[simp] theorem SetData.string_mem_strings {r : Repertoire} {s : String} :
    (strings r).mem (Value.string.{u} s) ↔ ∀ c ∈ s.toList, c ∈ r := by
  simp [mem_strings, Value.string_injective.eq_iff]

theorem SetData.string_mem_strings_iff_firstOutside {r : Repertoire} {s : String} :
    (strings r).mem (Value.string.{u} s) ↔ r.firstOutside s = none := by
  simp [Repertoire.firstOutside_eq_none]

theorem SetData.empty_string_mem_strings (r : Repertoire) : (strings r).mem (Value.string.{u} "") :=
  string_mem_strings.mpr (by simp)

/-- `Seq(Char)` is closed under concatenation of decoded strings. -/
theorem SetData.append_mem_strings {r : Repertoire} {s t : String}
    (hs : (strings r).mem (Value.string.{u} s)) (ht : (strings r).mem (Value.string.{u} t)) :
    (strings r).mem (Value.string.{u} (s ++ t)) := by
  simp only [string_mem_strings, String.toList_append, List.mem_append] at *
  exact fun c h => h.elim (hs c) (ht c)

/-- Every contiguous substring of a member is a member. -/
theorem SetData.substring_mem_strings {r : Repertoire} {s : String}
    (hs : (strings r).mem (Value.string.{u} s)) (a b : Nat) :
    (strings r).mem (Value.string.{u} (String.ofList ((s.toList.drop a).take b))) :=
  string_mem_strings.mpr fun c hc => string_mem_strings.mp hs c
    (List.mem_of_mem_drop (List.mem_of_mem_take (by simpa using hc)))

/-- A tuple with an integer position, such as `"ab" \o <<1>>`, is in no `STRING`. -/
theorem SetData.tuple_integer_not_mem_strings {r : Repertoire} (xs ys : List Value.{u}) (n : Int) :
    ¬ (strings r).mem (Value.tuple (xs ++ Value.integer n :: ys)) :=
  StringProofs.tuple_integer_not_mem_strings xs ys n

namespace Value

/-- `STRING` is the reference `Seq(Char)`. -/
@[simp] theorem seq_characters (invalid : SequencePolicy.{u}) (r : Repertoire) :
    seq invalid (set (SetData.characters r)) = set (SetData.strings r) :=
  seq_set invalid _

theorem string_eq_tuple_iff {s : String} {xs : List Value.{u}} :
    string s = tuple xs ↔ s.toList.map character = xs :=
  StringProofs.string_eq_tuple_iff

theorem character_ne_integer (c : Char) (n : Int) : character.{u} c ≠ integer n :=
  StringProofs.character_ne_integer c n

/-- A string equals an integer tuple only when both are empty: `"" = << >>`. -/
theorem string_eq_integer_tuple_iff {s : String} {ns : List Int} :
    string.{u} s = tuple (ns.map integer) ↔ s = "" ∧ ns = [] :=
  StringProofs.string_eq_integer_tuple_iff

@[simp] theorem len_string (invalid : SequencePolicy.{u}) (s : String) :
    len invalid (string s) = integer s.length := by
  rw [string, len_tuple, List.length_map, String.length_toList]

/-! The pinned `Len`, `\o` and `SubSeq` bodies on decoded strings. These are
the reference values: a string is a tuple of characters (§16.1.10). -/

/-- The pinned `Len` choice of a decoded string is its character count. -/
@[simp] theorem lenChoice_string (policy : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (s : String) : lenChoice policy choice (string s) = integer s.length := by
  rw [string, lenChoice_tuple, List.length_map, String.length_toList]

/-- The pinned `\o` body on two decoded strings is the decoded concatenation. -/
theorem concatBody_string (policy : Unspecified.{u}) (s t : String) :
    concatBody policy (string s) (string t) s.length t.length = string (s ++ t) :=
  StringProofs.concatBody_string policy s t

/-- In-domain `SubSeq`, `1 ≤ m ≤ n + 1 ≤ Len(s) + 1`, of a decoded string is
the decoded substring of `n + 1 - m` characters from position `m`. -/
theorem subSeq_string (policy : Unspecified.{u}) (s : String) {m n : Int} (lo : 1 ≤ m)
    (hi : n ≤ s.length) (ordered : m ≤ n + 1) :
    subSeq policy (string s) m n =
      string (String.ofList ((s.toList.drop (m - 1).toNat).take (n + 1 - m).toNat)) :=
  StringProofs.subSeq_string policy s lo hi ordered

end Value

end Silmaril.Logic.Temporal.TLA.Data.Tagged
