module

public import Silmaril.Formats.Grammar.Alphabet.Prefix.Defs
import Silmaril.Formats.Grammar.Alphabet.Thms
import Silmaril.Proofs.Formats.Grammar.Alphabet.Prefix.Basic
import Silmaril.Semantics.Accept.Regex.Thms

public section
namespace Silmaril.Formats.Grammar.Alphabet.AsciiClass

open Silmaril.Accept.Regex (Expr mem_letters)

variable {cls : AsciiClass} {input values rest : Tokenization.Bytes} {b : UInt8}

/-- At the same numeric code point both checked tests return the same member or
both reject. This compares one byte and one scalar by code point. -/
theorem ofByte?_eq_ofChar? (cls : AsciiClass) (b : UInt8) :
    cls.ofByte? b = cls.ofChar? (Char.ofNat b.toNat) :=
  Proofs.Formats.Grammar.Alphabet.Prefix.ofByte?_eq_ofChar? cls b

/-- The byte expression accepts exactly the one-byte spellings of checked members. -/
theorem mem_byteRegex_iff {word : Tokenization.Bytes} :
    word ∈ cls.byteRegex.eval Empty.elim ↔ ∃ a : cls.Member, word = [a.val.toByte] := by
  simp only [byteRegex, Expr.eval_cls, mem_letters, testByte_iff]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨_, ⟨a, rfl⟩, h⟩⟩

/-- The scalar expression accepts exactly the one-scalar spellings of the same class. -/
theorem mem_scalarRegex_iff {word : List Char} :
    word ∈ cls.scalarRegex.eval Empty.elim ↔ ∃ a : cls.Member, word = [a.val.toChar] := by
  simp only [scalarRegex, Expr.eval_cls, mem_letters, testChar_iff]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨_, ⟨a, rfl⟩, h⟩⟩

/-- Singleton language membership agrees under the numeric code-point comparison. -/
theorem mem_byteRegex_iff_mem_scalarRegex (cls : AsciiClass) (b : UInt8) :
    [b] ∈ cls.byteRegex.eval Empty.elim ↔
      [Char.ofNat b.toNat] ∈ cls.scalarRegex.eval Empty.elim := by
  simpa [byteRegex, scalarRegex, testByte, testChar] using
    (congrArg (fun result : Option cls.Member => result.isSome = true)
      (cls.ofByte?_eq_ofChar? b)).to_iff

theorem byteParser_models (cls : AsciiClass) : Prefix.Models cls.byteParser cls.byteSpec :=
  Proofs.Formats.Grammar.Alphabet.Prefix.byteParser_models cls

/-- A successful step consumes exactly the matched byte and returns the original suffix. -/
theorem byteParser_eq_some_iff :
    cls.byteParser input = some (b, rest) ↔
      input = b :: rest ∧ [b] ∈ cls.byteRegex.eval Empty.elim :=
  Proofs.Formats.Grammar.Alphabet.Prefix.byteParser_eq_some_iff

/-- Every successful step makes strict progress, even if the remainder is empty. -/
theorem byteParser_progress (h : cls.byteParser input = some (b, rest)) :
    input.length = rest.length + 1 := by
  rw [(byteParser_eq_some_iff.mp h).1, List.length_cons]

/-- The value matches the star expression, and the unchanged suffix satisfies
the greedy stopping condition. The value may be empty. -/
theorem manyBytes_eq_some_iff :
    cls.manyBytes input = some (values, rest) ↔
      input = values ++ rest ∧ values ∈ cls.byteRegex.star.eval Empty.elim ∧ cls.Stops rest :=
  Proofs.Formats.Grammar.Alphabet.Prefix.manyBytes_eq_some_iff

/-- A one-or-more match is a star match with at least one byte. -/
theorem mem_byteRegex_oneOrMore_iff :
    values ∈ cls.byteRegex.oneOrMore.eval Empty.elim ↔
      values ≠ [] ∧ values ∈ cls.byteRegex.star.eval Empty.elim :=
  Proofs.Formats.Grammar.Alphabet.Prefix.mem_byteRegex_oneOrMore_iff

/-- The one-or-more parser uses the same greedy stopping condition and consumes
a nonempty word. -/
theorem oneOrMoreBytes_eq_some_iff :
    cls.oneOrMoreBytes input = some (values, rest) ↔
      input = values ++ rest ∧ values ∈ cls.byteRegex.oneOrMore.eval Empty.elim ∧ cls.Stops rest :=
  Proofs.Formats.Grammar.Alphabet.Prefix.oneOrMoreBytes_eq_some_iff

/-- The nonempty match leaves a strictly shorter suffix. -/
theorem oneOrMoreBytes_progress (h : cls.oneOrMoreBytes input = some (values, rest)) :
    rest.length < input.length := by
  obtain ⟨hsplit, hword, _⟩ := oneOrMoreBytes_eq_some_iff.mp h
  rw [hsplit, List.length_append]
  exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr (mem_byteRegex_oneOrMore_iff.mp hword).1)

/-- The reported stop is the length in bytes of the consumed word. -/
theorem observe_manyBytes_iff {result : Prefix.Observation Tokenization.Bytes} :
    Prefix.observe cls.manyBytes input = some result ↔
      input = result.value ++ result.rest ∧
        result.value ∈ cls.byteRegex.star.eval Empty.elim ∧ cls.Stops result.rest ∧
        result.stop = result.value.length :=
  Proofs.Formats.Grammar.Alphabet.Prefix.observe_manyBytes_iff

end Silmaril.Formats.Grammar.Alphabet.AsciiClass
