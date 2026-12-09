module

public import Silmaril.Formats.Tokenization.ToyEd.Defs
import Silmaril.Formats.Ascii.Checked.Thms
import Silmaril.Proofs.Formats.Tokenization.ToyEd.Basic

public section

namespace Silmaril.Formats.Tokenization.ToyEd

open Grammar.Alphabet (CaselessLatin CasedLatin LetterCase)
open Formats.Ascii.Checked (Text)

theorem Word.ofAscii?_eq_some_iff {text : Text} {word : Word} :
    ofAscii? text = some word ↔ word.toAscii = text :=
  Proofs.Formats.Tokenization.ToyEd.ofAscii?_eq_some_iff

theorem Word.ofString?_eq_some_iff {input : String} {word : Word} :
    ofString? input = some word ↔ word.toAscii.toString = input :=
  Proofs.Formats.Tokenization.ToyEd.ofString?_eq_some_iff

theorem Word.ofBytes?_eq_some_iff {input : Bytes} {word : Word} :
    ofBytes? input = some word ↔ word.toAscii.toBytes = input :=
  Proofs.Formats.Tokenization.ToyEd.ofBytes?_eq_some_iff

theorem Word.utf8_toString (word : Word) :
    word.toAscii.toString.toUTF8.data.toList = word.toAscii.toBytes :=
  word.toAscii.utf8_toString

/-- Splitting preserves all folded letters, in order. -/
theorem split_folded (letters : List CaselessLatin) : (split letters).folded = letters :=
  Proofs.Formats.Tokenization.ToyEd.split_folded letters

/-- The selected suffix is exactly the terminal `ed` with at least two preceding letters. -/
theorem split_ed_iff (letters : List CaselessLatin) :
    (split letters).suffix = .ed ↔ ∃ stem, 2 ≤ stem.length ∧ letters = stem ++ Suffix.ed.letters :=
  Proofs.Formats.Tokenization.ToyEd.split_ed_iff letters

/-- The existing regex matcher gives the same suffix decision as the direct split. -/
theorem suffixRegex_iff (letters : List CaselessLatin) :
    suffixRegex.matchB Empty.elim letters = true ↔ (split letters).suffix = .ed :=
  Proofs.Formats.Tokenization.ToyEd.suffixRegex_iff letters

/-! ## Forgetting annotations commutes with normalization -/

theorem normalizeCased_toCompound :
    CasedToken.compound ∘ normalizeCased = normalizeCompound := rfl

theorem normalizeCompound_toStem :
    CompoundToken.stem ∘ normalizeCompound = normalizeStem := rfl

theorem forget_toStem :
    CompoundToken.stem ∘ CasedToken.compound = CasedToken.toStem := rfl

theorem normalizeCased_toStem :
    CasedToken.toStem ∘ normalizeCased = normalizeStem := rfl

/-! ## Exact spelling -/

theorem CasedToken.spelling?_eq_some_iff {token : CasedToken} {word : Word} :
    token.spelling? = some word ↔
      token.compound.folded = word.letters.map CasedLatin.fold ∧
        token.cases = word.letters.map CasedLatin.letterCase :=
  Proofs.Formats.Tokenization.ToyEd.spelling?_eq_some_iff

/-- Every accepted occurrence survives normalization and spelling exactly. -/
theorem spelling?_normalizeCased (word : Word) : (normalizeCased word).spelling? = some word :=
  CasedToken.spelling?_eq_some_iff.mpr ⟨split_folded _, rfl⟩

theorem normalizeCased_injective : Function.Injective normalizeCased := by
  intro left right same
  exact Option.some.inj (by rw [← spelling?_normalizeCased left, same, spelling?_normalizeCased])

/-- Reanalyzing a recoverable spelling yields the original token when its
compound is the one selected by the split rule. -/
theorem normalizeCased_of_spelling {token : CasedToken} {word : Word}
    (h : token.spelling? = some word) (hsplit : split token.compound.folded = token.compound) :
    normalizeCased word = token :=
  Proofs.Formats.Tokenization.ToyEd.normalizeCased_of_spelling h hsplit

/-- One initial case value recovers exactly the occurrences with the chosen
initial case and a wholly lowercase tail. -/
theorem spelling?_withInitialCase_iff (word : Word) (initial : LetterCase) :
    ((normalizeCompound word).withInitialCase initial).spelling? = some word ↔
      word.letters.map CasedLatin.letterCase =
        initial :: List.replicate (word.letters.length - 1) .lower :=
  Proofs.Formats.Tokenization.ToyEd.spelling?_withInitialCase_iff word initial

/-- A canonical annotated token denotes exactly the bytes of its recoverable
spelling. Noncanonical splits have an empty denotation. -/
theorem family_iff {token : CasedToken} {input : Bytes} :
    family token input ↔
      split token.compound.folded = token.compound ∧
        ∃ word, token.spelling? = some word ∧ word.toAscii.toBytes = input :=
  Proofs.Formats.Tokenization.ToyEd.family_iff

end Silmaril.Formats.Tokenization.ToyEd
