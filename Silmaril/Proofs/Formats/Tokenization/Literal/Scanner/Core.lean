module

public import Silmaril.Formats.Tokenization.Literal.Scanner.Defs
import all Silmaril.Formats.Tokenization.Literal.Scanner.Defs
import Init.Data.List.TakeDrop

public section

namespace Silmaril.Proofs.Formats.Tokenization.Literal.Scanner

open Silmaril.Formats.Tokenization.Literal
open Silmaril.Formats.Tokenization.Literal.Scanner

universe u v w x

variable {α : Type u} {β : Type x} {τ : Type v} {σ : Type w}

theorem choose_spec (lookup : Nat → Option τ) (base fuel : Nat) :
    let d := choose lookup base fuel
    base ≤ d.extra ∧ d.extra ≤ base + fuel ∧
      (∀ n, d.extra < n → n ≤ base + fuel → lookup n = none) ∧
      match d.kind with
      | .matched v => lookup d.extra = some v
      | .unknown => d.extra = base ∧ lookup base = none
      | .whitespace => False := by
  induction fuel with
  | zero =>
    cases h : lookup base <;> simpa [choose, h] using
      (show (∀ n : Nat, base < n → n ≤ base → lookup n = none) from
        fun _ hlt hle => absurd hlt (Nat.not_lt_of_ge hle))
  | succ fuel ih =>
    cases h : lookup (base + (fuel + 1)) with
    | some v =>
      refine ⟨by simp [choose, h], by simp [choose, h], ?_, by simp [choose, h]⟩
      simp only [choose, h]
      intro n hlt hle
      omega
    | none =>
      simp only [choose, h]
      obtain ⟨hlower, hupper, hmiss, hkind⟩ := ih
      refine ⟨hlower, by omega, ?_, hkind⟩
      intro n hlt hle
      by_cases hn : n = base + (fuel + 1)
      · simpa [hn] using h
      · exact hmiss n hlt (by omega)

theorem probes_congr {f g : Nat → Option τ} (base fuel : Nat)
    (h : ∀ n ∈ probes f base fuel, f n = g n) :
    choose f base fuel = choose g base fuel := by
  induction fuel with
  | zero =>
    have he := h base (by simp [probes])
    simp [choose, he]
  | succ fuel ih =>
    have he := h (base + (fuel + 1)) (by simp [probes])
    cases hf : f (base + (fuel + 1)) with
    | none =>
      simp only [choose, ← he, hf]
      exact ih fun n hn => h n (by simp [probes, hf, hn])
    | some v => simp [choose, ← he, hf]

private theorem successful_probe {f : Nat → Option τ} {base fuel n : Nat} {v : τ}
    (hn : n ∈ probes f base fuel) (hv : f n = some v) :
    choose f base fuel = ⟨n, .matched v⟩ := by
  induction fuel with
  | zero =>
    have he : n = base := by simpa [probes] using hn
    subst n
    simp [choose, hv]
  | succ fuel ih =>
    by_cases he : n = base + (fuel + 1)
    · subst n
      simp [choose, hv]
    · cases hf : f (base + (fuel + 1)) with
      | none =>
        simp only [choose, hf]
        exact ih (by simpa [probes, he, hf] using hn)
      | some u => simp [probes, he, hf] at hn

private theorem decideAt_congr (classifier : α → Class) {f g : Lookup (List α) τ}
    (head : α) (tail : List α)
    (h : ∀ k ∈ queriesAt classifier f head tail, f k = g k) :
    decideAt classifier f head tail = decideAt classifier g head tail := by
  cases hs : site classifier head tail with
  | space extra => simp [decideAt, hs]
  | search base fuel =>
    simp only [decideAt, hs]
    apply probes_congr
    intro n hn
    exact h _ (by simp only [queriesAt, hs]; exact List.mem_map_of_mem hn)

private theorem take_run (tail : List α) (p : α → Bool) :
    tail.take (tail.takeWhile p).length = tail.takeWhile p :=
  (congrArg (List.take (tail.takeWhile p).length) List.takeWhile_append_dropWhile.symm).trans
    List.take_append_length

private theorem drop_run (tail : List α) (p : α → Bool) :
    tail.drop (tail.takeWhile p).length = tail.dropWhile p :=
  (congrArg (List.drop (tail.takeWhile p).length) List.takeWhile_append_dropWhile.symm).trans
    List.drop_append_length

theorem scanBy_word (classifier : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) (h : classifier head = .word) :
    let isWord := fun a => classifier a == .word
    let lexeme := head :: tail.takeWhile isWord
    scanBy classifier lookup (head :: tail) =
      ⟨lexeme, (lookup lexeme).elim .unknown .matched⟩ ::
        scanBy classifier lookup (tail.dropWhile isWord) := by
  simp [scanBy, decideAt, site, h, choose, key, take_run, drop_run]

theorem scanBy_whitespace (classifier : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) (h : classifier head = .whitespace) :
    let isSpace := fun a => classifier a == .whitespace
    scanBy classifier lookup (head :: tail) =
      ⟨head :: tail.takeWhile isSpace, .whitespace⟩ ::
        scanBy classifier lookup (tail.dropWhile isSpace) := by
  simp [scanBy, decideAt, site, h, key, take_run, drop_run]

theorem scanBy_punctuation (classifier : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) (h : classifier head = .punctuation) :
    let extra := (tail.takeWhile fun a => classifier a == .punctuation).length
    let d := choose (fun n => lookup (head :: tail.take n)) 0 extra
    scanBy classifier lookup (head :: tail) =
      ⟨head :: tail.take d.extra, d.kind⟩ :: scanBy classifier lookup (tail.drop d.extra) := by
  simp [scanBy, decideAt, site, h, key]

theorem empty_not_queried (classifier : α → Class) (lookup : Lookup (List α) τ)
    (input : List α) : [] ∉ queriesBy classifier lookup input := by
  cases input with
  | nil => simp [queriesBy]
  | cons head tail =>
    rw [queriesBy, List.mem_append]
    rintro (h | h)
    · cases hs : site classifier head tail with
      | space extra => simp [queriesAt, hs] at h
      | search base fuel => simp [queriesAt, hs, List.mem_map, key] at h
    · exact empty_not_queried classifier lookup _ h
termination_by input.length
decreasing_by simp [List.length_drop]; omega

theorem scanBy_agree (classifier : α → Class) {f g : Lookup (List α) τ}
    (input : List α) (h : ∀ k ∈ queriesBy classifier f input, f k = g k) :
    scanBy classifier f input = scanBy classifier g input := by
  cases hi : input with
  | nil => simp [scanBy]
  | cons head tail =>
    rw [hi, queriesBy] at h
    have hd := decideAt_congr classifier head tail
      (fun k hk => h k (List.mem_append_left _ hk))
    simp only [scanBy, ← hd]
    congr 1
    exact scanBy_agree classifier _ (fun k hk => h k (List.mem_append_right _ hk))
termination_by input.length
decreasing_by simp [hi, List.length_drop]; omega

theorem queried_hit_is_matched (classifier : α → Class) (f : Lookup (List α) τ)
    (input : List α) {k : List α} {v : τ}
    (hq : k ∈ queriesBy classifier f input) (hv : f k = some v) :
    k ∈ matchedKeys (scanBy classifier f input) := by
  cases hi : input with
  | nil => simp [hi, queriesBy] at hq
  | cons head tail =>
    rw [hi, queriesBy, List.mem_append] at hq
    rw [scanBy]
    rcases hq with hq | hq
    · cases hs : site classifier head tail with
      | space n => simp [queriesAt, hs] at hq
      | search base fuel =>
        rw [queriesAt, hs, List.mem_map] at hq
        obtain ⟨n, hn, rfl⟩ := hq
        have hd := successful_probe hn hv
        simp [decideAt, hs, hd, matchedKeys]
    · have hm := queried_hit_is_matched classifier f _ hq hv
      simp only [matchedKeys, List.filterMap_cons] at hm ⊢
      split
      · exact hm
      · exact List.mem_cons_of_mem _ hm
termination_by input.length
decreasing_by simp [hi, List.length_drop]; omega

theorem matched_lookup (classifier : α → Class) (f : Lookup (List α) τ)
    (input : List α) {k : List α} {v : τ}
    (h : (⟨k, .matched v⟩ : Token α τ) ∈ scanBy classifier f input) : f k = some v := by
  cases hi : input with
  | nil => simp [hi, scanBy] at h
  | cons head tail =>
    rw [hi, scanBy, List.mem_cons] at h
    rcases h with he | hm
    · cases hs : site classifier head tail with
      | space n => simp [decideAt, hs] at he
      | search base fuel =>
        rw [decideAt, hs] at he
        injection he with hkey hkind
        rw [hkey]
        have spec := (choose_spec (fun n => f (key head tail n)) base fuel).2.2.2
        simpa [← hkind] using spec
    · exact matched_lookup classifier f _ hm
termination_by input.length
decreasing_by simp [hi, List.length_drop]; omega

private theorem choose_map (f : Nat → Option τ) (g : Nat → Option σ) (value : τ → σ)
    (base fuel : Nat) (h : ∀ n, g n = (f n).map value) :
    choose g base fuel = ⟨(choose f base fuel).extra, (choose f base fuel).kind.map value⟩ := by
  induction fuel with
  | zero => cases hf : f base <;> simp [choose, h, hf, Kind.map]
  | succ fuel ih =>
    cases hf : f (base + (fuel + 1)) <;> simp [choose, h, hf, ih, Kind.map]

private theorem site_map (classifier : α → Class) (classifier' : β → Class)
    (symbol : α → β) (hc : ∀ a, classifier' (symbol a) = classifier a)
    (head : α) (tail : List α) :
    site classifier' (symbol head) (tail.map symbol) = site classifier head tail := by
  simp [site, List.takeWhile_map, Function.comp_def, hc]

theorem scanBy_map (classifier : α → Class) (classifier' : β → Class)
    (f : Lookup (List α) τ) (g : Lookup (List β) σ) (symbol : α → β) (value : τ → σ)
    (hc : ∀ a, classifier' (symbol a) = classifier a)
    (hf : ∀ k, g (k.map symbol) = (f k).map value) (input : List α) :
    scanBy classifier' g (input.map symbol) =
      (scanBy classifier f input).map (Token.map (List.map symbol) value) := by
  cases input with
  | nil => simp [scanBy]
  | cons head tail =>
    have hd :
        decideAt classifier' g (symbol head) (tail.map symbol) =
          ⟨(decideAt classifier f head tail).extra,
            (decideAt classifier f head tail).kind.map value⟩ := by
      unfold decideAt
      rw [site_map classifier classifier' symbol hc]
      cases site classifier head tail with
      | space extra => rfl
      | search base fuel =>
        apply choose_map
        intro n
        simpa only [key, List.map_cons, List.map_take] using hf (key head tail n)
    simp only [List.map_cons, scanBy, hd, Token.map, key, List.map_take, ← List.map_drop]
    congr 1
    exact scanBy_map classifier classifier' f g symbol value hc hf _
termination_by input.length
decreasing_by simp [List.length_drop]; omega

theorem scanBy_lossless (classifier : α → Class) (lookup : Lookup (List α) τ)
    (input : List α) : (scanBy classifier lookup input).flatMap Token.lexeme = input := by
  cases input with
  | nil => simp [scanBy]
  | cons head tail =>
    rw [scanBy, List.flatMap_cons, scanBy_lossless classifier lookup]
    simp [key]
termination_by input.length
decreasing_by simp [List.length_drop]; omega

theorem scanBy_nonempty (classifier : α → Class) (lookup : Lookup (List α) τ)
    (input : List α) (t : Token α τ) (h : t ∈ scanBy classifier lookup input) :
    t.lexeme ≠ [] := by
  cases hi : input with
  | nil => simp [hi, scanBy] at h
  | cons head tail =>
    rw [hi, scanBy, List.mem_cons] at h
    rcases h with rfl | h
    · simp [key]
    · exact scanBy_nonempty classifier lookup _ t h
termination_by input.length
decreasing_by simp [hi, List.length_drop]; omega

theorem located_slice (start : Nat) (tokens : List (Token α τ)) (item : Located α τ)
    (h : item ∈ locate start tokens) :
    start ≤ item.start ∧ item.stop = item.start + item.token.lexeme.length ∧
      item.stop ≤ start + (tokens.flatMap Token.lexeme).length ∧
      ((tokens.flatMap Token.lexeme).drop (item.start - start)).take
        (item.stop - item.start) = item.token.lexeme := by
  induction tokens generalizing start with
  | nil => simp [locate] at h
  | cons t ts ih =>
    rw [locate, List.mem_cons] at h
    simp only [List.flatMap_cons, List.length_append]
    rcases h with rfl | h
    · simp
    · obtain ⟨hstart, hstop, hbound, hslice⟩ := ih _ h
      refine ⟨by omega, hstop, by omega, ?_⟩
      have hoffset : item.start - start =
          t.lexeme.length + (item.start - (start + t.lexeme.length)) := by omega
      rw [hoffset, List.drop_length_add_append]
      exact hslice

end Silmaril.Proofs.Formats.Tokenization.Literal.Scanner
