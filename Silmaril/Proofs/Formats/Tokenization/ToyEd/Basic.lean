module

public import Silmaril.Formats.Tokenization.ToyEd.Defs
import Silmaril.Formats.Ascii.Checked.Thms
import Silmaril.Formats.Grammar.Alphabet.Thms
import Silmaril.Semantics.Accept.Regex.Thms
import Init.Data.List.Monadic
import Init.Data.List.Zip

public section

namespace Silmaril.Proofs.Formats.Tokenization.ToyEd

open Silmaril.Formats.Tokenization.ToyEd
open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Formats.Ascii.Checked (Text)
open Silmaril.Formats.Grammar.Alphabet (AsciiChar CaselessLatin CasedLatin LetterCase)
open Silmaril.Accept.Regex (Expr)

private theorem ofLetters?_eq_some_iff {letters : List CasedLatin} {word : Word} :
    Word.ofLetters? letters = some word ↔ letters = word.letters := by
  cases letters with
  | nil => simp [Word.ofLetters?, Ne.symm word.nonempty]
  | cons c cs => cases word; simp [Word.ofLetters?]

private theorem latin_mapM_eq_some_iff (input : List AsciiChar) (letters : List CasedLatin) :
    input.mapM CasedLatin.ofAscii? = some letters ↔ letters.map CasedLatin.toAscii = input := by
  induction input generalizing letters with
  | nil => cases letters <;> simp
  | cons c cs ih =>
    rw [List.mapM_cons]
    change ((CasedLatin.ofAscii? c).bind fun l =>
      (cs.mapM CasedLatin.ofAscii?).bind fun ls => some (l :: ls)) = some letters ↔ _
    simp only [Option.bind_eq_some_iff, Option.some.injEq, CasedLatin.ofAscii?_eq_some_iff, ih]
    constructor
    · rintro ⟨l, rfl, ls, rfl, rfl⟩
      rfl
    · cases letters with
      | nil => simp
      | cons l ls =>
        intro h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨l, rfl, ls, rfl, rfl⟩

theorem ofAscii?_eq_some_iff {text : Text} {word : Word} :
    Word.ofAscii? text = some word ↔ word.toAscii = text := by
  simp only [Word.ofAscii?, Option.bind_eq_some_iff, ofLetters?_eq_some_iff,
    latin_mapM_eq_some_iff]
  constructor
  · rintro ⟨_, h, rfl⟩
    rw [Word.toAscii, h, Text.ofList_toList]
  · rintro rfl
    exact ⟨word.letters, (Text.toList_ofList _).symm, rfl⟩

theorem ofString?_eq_some_iff {input : String} {word : Word} :
    Word.ofString? input = some word ↔ word.toAscii.toString = input := by
  simp only [Word.ofString?, Option.bind_eq_some_iff, Text.ofString?_eq_some_iff,
    ofAscii?_eq_some_iff]
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem ofBytes?_eq_some_iff {input : Bytes} {word : Word} :
    Word.ofBytes? input = some word ↔ word.toAscii.toBytes = input := by
  simp only [Word.ofBytes?, Option.bind_eq_some_iff, Text.ofBytes?_eq_some_iff,
    ofAscii?_eq_some_iff]
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem split_folded (letters : List CaselessLatin) : (split letters).folded = letters := by
  dsimp only [split]
  split
  · rename_i h
    exact (congrArg (letters.take _ ++ ·) h.2.symm).trans (List.take_append_drop _ letters)
  · simp [CompoundToken.folded, Suffix.letters]

theorem split_ed_iff (letters : List CaselessLatin) :
    (split letters).suffix = .ed ↔ ∃ stem, 2 ≤ stem.length ∧ letters = stem ++ Suffix.ed.letters := by
  constructor
  · intro h
    dsimp only [split] at h
    split at h
    · rename_i cut
      refine ⟨letters.take (letters.length - Suffix.ed.letters.length), ?_, ?_⟩
      · rw [List.length_take_of_le (Nat.sub_le _ _)]
        exact cut.1
      · exact (List.take_append_drop _ letters).symm.trans (congrArg (letters.take _ ++ ·) cut.2)
    · cases h
  · rintro ⟨stem, h, rfl⟩
    simp [split, h]

private theorem regex_stem_iff (letters : List CaselessLatin) :
    letters ∈ ((Expr.cls (fun _ => true) : Expr Empty CaselessLatin).repAtLeast 2).eval
      Empty.elim ↔ 2 ≤ letters.length := by
  simp only [Expr.eval_repAtLeast, Expr.eval_cls, Accept.Regex.repAtLeast, pow_succ, pow_zero,
    one_mul, Language.mem_mul, Accept.Regex.mem_letters, Accept.Regex.mem_kstar_letters, true_and]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, tail, _, rfl⟩
    simp
  · match letters with
    | [] => simp
    | [_] => simp
    | a :: b :: tail =>
      intro _
      exact ⟨[a, b], ⟨[a], ⟨a, rfl⟩, [b], ⟨b, rfl⟩, rfl⟩, tail, by simp, rfl⟩

theorem suffixRegex_iff (letters : List CaselessLatin) :
    suffixRegex.matchB Empty.elim letters = true ↔ (split letters).suffix = .ed := by
  rw [Expr.decides_matchB (ρ := Empty.elim) (fun i => i.elim) suffixRegex letters, split_ed_iff]
  simp only [suffixRegex, Expr.eval_comp, Expr.eval_word]
  exact ⟨fun ⟨stem, h, _, rfl, eq⟩ => ⟨stem, (regex_stem_iff stem).mp h, eq.symm⟩,
    fun ⟨stem, h, eq⟩ => ⟨stem, (regex_stem_iff stem).mpr h, _, rfl, eq.symm⟩⟩

private theorem zip_cases_eq_iff {indices : List CaselessLatin} {cases : List LetterCase}
    {letters : List CasedLatin} (halign : indices.length = cases.length) :
    List.zipWith CasedLatin.mk indices cases = letters ↔
      indices = letters.map CasedLatin.fold ∧ cases = letters.map CasedLatin.letterCase := by
  induction indices generalizing cases letters with
  | nil =>
    cases cases with
    | nil => cases letters <;> simp
    | cons _ _ => simp at halign
  | cons i indices ih =>
    cases cases with
    | nil => simp at halign
    | cons c cases =>
      cases letters with
      | nil => simp
      | cons l letters =>
        cases l
        simp only [List.zipWith_cons_cons, List.cons.injEq, CasedLatin.mk.injEq, List.map_cons,
          CasedLatin.fold, List.length_cons, Nat.succ.injEq] at halign ⊢
        rw [ih halign]
        exact and_and_and_comm

theorem spelling?_eq_some_iff {token : CasedToken} {word : Word} :
    token.spelling? = some word ↔
      token.compound.folded = word.letters.map CasedLatin.fold ∧
        token.cases = word.letters.map CasedLatin.letterCase := by
  unfold CasedToken.spelling?
  by_cases h : token.compound.folded.length = token.cases.length
  · simp only [ite_eq_left h, ofLetters?_eq_some_iff, zip_cases_eq_iff h]
  · simp only [ite_eq_right h, reduceCtorEq, false_iff]
    rintro ⟨folded, annotations⟩
    apply h
    rw [folded, annotations, List.length_map, List.length_map]

theorem normalizeCased_of_spelling {token : CasedToken} {word : Word}
    (h : token.spelling? = some word) (hsplit : split token.compound.folded = token.compound) :
    normalizeCased word = token := by
  obtain ⟨folded, annotations⟩ := spelling?_eq_some_iff.mp h
  cases token
  simp only [normalizeCased, normalizeCompound, ← folded, hsplit, ← annotations]

theorem spelling?_withInitialCase_iff (word : Word) (initial : LetterCase) :
    ((normalizeCompound word).withInitialCase initial).spelling? = some word ↔
      word.letters.map CasedLatin.letterCase =
        initial :: List.replicate (word.letters.length - 1) .lower := by
  rw [spelling?_eq_some_iff]
  simp only [CompoundToken.withInitialCase, normalizeCompound, split_folded, List.length_map,
    true_and, eq_comm]

theorem family_iff {token : CasedToken} {input : Bytes} :
    family token input ↔
      split token.compound.folded = token.compound ∧
        ∃ word, token.spelling? = some word ∧ word.toAscii.toBytes = input := by
  simp only [family, Option.map_eq_some_iff, ofBytes?_eq_some_iff]
  constructor
  · rintro ⟨word, h, rfl⟩
    exact ⟨congrArg split (split_folded _), word,
      spelling?_eq_some_iff.mpr ⟨split_folded _, rfl⟩, h⟩
  · rintro ⟨hsplit, word, h, spelling⟩
    exact ⟨word, spelling, normalizeCased_of_spelling h hsplit⟩

end Silmaril.Proofs.Formats.Tokenization.ToyEd
