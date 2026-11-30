module

public import Silmaril.Servers.Redis.LcsArgv.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.LcsArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.LcsArgv

private theorem indexWidth_iff (options : List (Option OptionName)) (width : Bool) :
    indexWidth? options = some width ↔ IndexOptions options width := by
  cases width <;> simp only [IndexOptions, Bool.false_eq_true, ↓reduceIte]
  all_goals
    unfold indexWidth?
    split <;> simp_all

private theorem decodeIndex_iff (left right : Bytes) (options : List Bytes) (command : LcsArgv.Command) :
    decodeIndex left right options = .ok command ↔
      (∃ width, splitMinimum options = none ∧ IndexOptions (options.map optionName) width ∧
        command = .idx left right none width) ∨
      (∃ min words width, splitMinimum options = some (min, words) ∧
        IndexOptions (words.map optionName) width ∧
        command = .idx left right (some (minimum min)) width) := by
  cases split : splitMinimum options with
  | none =>
    cases width : indexWidth? (options.map optionName) <;>
      simp [decodeIndex, split, width, ← indexWidth_iff, eq_comm (a := command)]
  | some parts =>
    obtain ⟨min, words⟩ := parts
    cases width : indexWidth? (words.map optionName) with
    | none => simp [decodeIndex, split, width, ← indexWidth_iff]
    | some value => cases value <;>
        simp [decodeIndex, split, width, ← indexWidth_iff, eq_comm (a := command)]

private theorem splitMinimum_none {options : List Bytes} {width : Bool}
    (h : IndexOptions (options.map optionName) width) : splitMinimum options = none := by
  cases width
  · simp [IndexOptions] at h
    obtain ⟨word, rfl, _⟩ := h
    simp_all [splitMinimum]
  · simp [IndexOptions] at h
    rcases h with h | h <;>
      obtain ⟨a, tail, rfl, ha, h⟩ := List.map_eq_cons_iff.mp h <;>
      obtain ⟨b, rfl, _⟩ := List.map_eq_singleton_iff.mp h <;>
      simp_all [splitMinimum]

private theorem decodeOptions_iff (left right : Bytes) (options : List Bytes) (command : LcsArgv.Command) :
    decodeOptions left right options = .ok command ↔ Options left right options command := by
  constructor
  · intro h
    unfold decodeOptions at h
    split at h
    · cases h; exact .base
    · rename_i word
      split at h
      · rename_i wordLen
        cases h
        exact .len wordLen
      · rcases (decodeIndex_iff ..).mp h with ⟨width, _, grammar, rfl⟩ | ⟨min, words, width, split, grammar, rfl⟩
        · exact .idx grammar
        · exact .idxMin split grammar
    · rcases (decodeIndex_iff ..).mp h with ⟨width, _, grammar, rfl⟩ | ⟨min, words, width, split, grammar, rfl⟩
      · exact .idx grammar
      · exact .idxMin split grammar
  · intro h
    cases h with
    | base => rfl
    | len wordLen => simp [decodeOptions, wordLen]
    | @idx options width grammar =>
      have index := (decodeIndex_iff left right options _).mpr (.inl ⟨width, splitMinimum_none grammar, grammar, rfl⟩)
      cases options with
      | nil => cases width <;> simp [IndexOptions] at grammar
      | cons word rest =>
        cases rest with
        | nil =>
          cases width <;> simp_all [IndexOptions, decodeOptions]
        | cons a rest => exact index
    | @idxMin options min words width split grammar =>
      have index := (decodeIndex_iff left right options _).mpr (.inr ⟨min, words, width, split, grammar, rfl⟩)
      cases options with
      | nil => simp [splitMinimum] at split
      | cons word rest =>
        cases rest with
        | nil => simp [splitMinimum] at split
        | cons a rest => exact index

theorem decode_iff (argv : List Bytes) (command : LcsArgv.Command) :
    decode argv = some (.ok command) ↔ Parses argv command := by
  constructor
  · intro h
    rcases argv with _ | ⟨word, _ | ⟨left, _ | ⟨right, options⟩⟩⟩
    · simp [decode] at h
    · simp [decode, decodeArgs] at h
    · simp [decode, decodeArgs] at h
    · simp only [decode] at h
      split at h
      · rename_i name
        exact .command name ((decodeOptions_iff ..).mp (Option.some.inj h))
      · cases h
  · rintro ⟨name, options⟩
    simp [decode, name, decodeArgs, (decodeOptions_iff ..).mpr options]

theorem wrongArity_iff (argv : List Bytes) :
    decode argv = some (.error .wrongArity) ↔
      ∃ word args, argv = word :: args ∧ foldName word = token ∧ args.length < 2 := by
  rcases argv with _ | ⟨word, _ | ⟨left, _ | ⟨right, options⟩⟩⟩
  · simp [decode]
  · simp [decode, decodeArgs, ite_eq_left_iff]
  · simp [decode, decodeArgs, ite_eq_left_iff]
  · have noArity : decodeOptions left right options ≠ .error .wrongArity := by
      unfold decodeOptions
      split
      · simp
      · split
        · simp
        · unfold decodeIndex
          dsimp only
          split <;> simp
      · unfold decodeIndex
        dsimp only
        split <;> simp
    simp [decode, decodeArgs, noArity]

private theorem splitMinimum_length (options : List Bytes) (min : Bytes) (words : List Bytes)
    (h : splitMinimum options = some (min, words)) : options.length = words.length + 2 := by
  induction options generalizing min words with
  | nil => simp [splitMinimum] at h
  | cons first rest ih =>
    cases rest with
    | nil => simp [splitMinimum] at h
    | cons second tail =>
      by_cases keyword : optionName first = some .minMatchLen
      · simp [splitMinimum, keyword] at h
        simp [← h.2, Nat.add_assoc]
      · simp only [splitMinimum, keyword, ite_false, Option.map_eq_some_iff] at h
        obtain ⟨⟨operand, remaining⟩, found, pair⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
        have size := ih operand remaining found
        simp only [List.length_cons] at size ⊢
        omega

private theorem indexOptions_bound (options : List Bytes) (width : Bool)
    (h : IndexOptions (options.map optionName) width) : options.length ≤ 2 := by
  have shape {args : List (Option OptionName)} (eq : options.map optionName = args) :
      options.length = args.length := by simpa using congrArg List.length eq
  cases width
  · have size := shape h
    simp at size
    omega
  · change options.map optionName = _ ∨ options.map optionName = _ at h
    rcases h with h | h <;> simpa using (shape h).le

theorem argv_length {argv : List Bytes} {request : LcsArgv.Command} (h : Parses argv request) :
    3 ≤ argv.length ∧ argv.length ≤ 7 := by
  cases h with
  | command _ options =>
    simp only [List.length_cons]
    constructor
    · omega
    · cases options with
      | base => decide
      | len _ => simp
      | idx grammar => have bound := indexOptions_bound _ _ grammar; omega
      | idxMin split grammar =>
        have bound := indexOptions_bound _ _ grammar
        have size := splitMinimum_length _ _ _ split
        omega

end Silmaril.Proofs.Servers.Redis.LcsArgv
