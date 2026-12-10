module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Position
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Literals

/-! # Character widths, maximal prefixes and positional notation -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

theorem byteSize_bounds (xs : List Char) : xs.length ≤ byteSize xs ∧ byteSize xs ≤ 4 * xs.length := by
  refine ⟨length_le_size xs, ?_⟩
  induction xs with
  | nil => simp
  | cons c xs ih => have := c.utf8Size_le_four; simp only [List.length_cons, size_cons]; omega

private theorem after_push (p : Position) (xs : List Char) (c : Char) :
    after p (xs ++ [c]) = advance (after p xs) c := by
  by_cases hc : c = '\n'
  · subst c
    simp [after, advance, List.count_append, Nat.add_assoc, show '\n'.utf8Size = 1 from rfl]
  · by_cases hn : '\n' ∈ xs <;>
      simp [after, advance, List.count_append, hc, Ne.symm hc, hn, Nat.add_assoc] <;> omega

private theorem after_by (p : Position) (xs : List Char) : after p xs = advanceBy p xs := by
  have go (ys : List Char) : after p ys.reverse = advanceBy p ys.reverse := by
    induction ys with
    | nil => simp [after, advanceBy]
    | cons c ys ih => rw [List.reverse_cons, after_push, ih]; simp [advanceBy]
  simpa using go xs.reverse

theorem after_append (p : Position) (xs ys : List Char) : after p (xs ++ ys) = after (after p xs) ys := by
  simp [after_by, advanceBy]

private theorem run_max (ok : Char → Bool) (cs : List Char) : Run ok (cs.takeWhile ok) (cs.dropWhile ok) := by
  refine ⟨List.all_takeWhile, ?_⟩
  have := List.head?_dropWhile_not ok cs
  cases h : (cs.dropWhile ok).head? <;> simp_all

private theorem run_split {ok xs rest} (h : Run ok xs rest) :
    (xs ++ rest).takeWhile ok = xs ∧ (xs ++ rest).dropWhile ok = rest := by
  have hb := List.all_eq_true.mp h.1
  rw [List.takeWhile_append_of_pos hb, List.dropWhile_append_of_pos hb]
  cases rest with
  | nil => simp
  | cons y ys =>
    have hy : ok y = false := h.2
    simp [hy]

theorem run_longest {ok xs rest ys} (h : Run ok xs rest) (hp : ys <+: xs ++ rest) (ha : ys.all ok = true) :
    ys <+: xs := by
  obtain ⟨tail, he⟩ := hp
  rw [← (run_split h).1, ← he, List.takeWhile_append_of_pos (List.all_eq_true.mp ha)]
  exact List.prefix_append ..

private theorem base_bound (b) : radix b ≤ 16 := by unfold radix; split <;> decide

private theorem digit_dec (c : Char) : (decide (digit c < 10)) = c.isDigit := by
  simp only [digit]
  split
  · rename_i hd
    rw [hd]
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hd
    simp at hd ⊢; omega
  · split <;> simp_all

private theorem numeral_iff {base acc xs n} (hb : base ≤ 16) : Numeral base acc xs n ↔
    xs.all (fun c => digit c < base) = true ∧ n = xs.foldl (fun a c => a * base + digit c) acc := by
  induction xs generalizing acc with
  | nil => constructor <;> first | intro h; cases h; simp | rintro ⟨_, rfl⟩; exact .nil
  | cons c xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.foldl_cons]
    constructor
    · intro h
      cases h with
      | cons hd lt hs =>
        obtain ⟨_, rfl⟩ := hexDigit_iff.mp hd
        exact ⟨⟨lt, (ih.mp hs).1⟩, (ih.mp hs).2⟩
    · rintro ⟨⟨lt, ha⟩, he⟩
      exact .cons (hexDigit_iff.mpr ⟨Nat.lt_of_lt_of_le lt hb, rfl⟩) lt (ih.mpr ⟨ha, he⟩)

private theorem digitEnd_iff {base rest} (hb : base ≤ 16) :
    DigitEnd base rest ↔ rest.head?.any (fun c => digit c < base) = false := by
  cases rest with
  | nil => simp [DigitEnd]
  | cons c cs =>
    simp only [DigitEnd, List.head?_cons, Option.any_some, decide_eq_false_iff_not, Option.some.injEq]
    constructor
    · intro h lt
      exact Nat.not_lt.mpr (h _ _ rfl (hexDigit_iff.mpr ⟨Nat.lt_of_lt_of_le lt hb, rfl⟩)) lt
    · rintro h _ _ rfl hd
      obtain ⟨_, rfl⟩ := hexDigit_iff.mp hd
      omega

private theorem numeral_run {base xs rest n} (hb : base ≤ 16) :
    Numeral base 0 xs n ∧ DigitEnd base rest ↔ Run (fun c => digit c < base) xs rest ∧ n = digits base xs := by
  rw [numeral_iff hb, digitEnd_iff hb]; unfold Run digits; grind

private theorem decimal_run {xs rest n} :
    Numeral 10 0 xs n ∧ DigitEnd 10 rest ↔ Run Char.isDigit xs rest ∧ n = digits 10 xs := by
  simpa only [digit_dec] using numeral_run (xs := xs) (rest := rest) (n := n) (by decide : 10 ≤ 16)

private abbrev decNumber (cs : List Char) :=
  let xs := cs.takeWhile Char.isDigit
  (Kind.literal (.num (String.ofList xs) (digits 10 xs)), xs, cs.dropWhile Char.isDigit)

private theorem based (b c : Char) (cs : List Char) :
    number ('0' :: b :: c :: cs) =
      if digit c < radix b then
        let xs := c :: cs.takeWhile (fun d => digit d < radix b)
        let raw := '0' :: b :: xs
        (.literal (.num (String.ofList raw) (digits (radix b) xs)), raw, cs.dropWhile (fun d => digit d < radix b))
      else decNumber ('0' :: b :: c :: cs) := by
  rfl

private theorem dec_of_no {cs} (h : ¬ RadixPrefix cs) : number cs = decNumber cs := by
  cases cs with
  | nil => rfl
  | cons a cs =>
    by_cases ha : a = '0'
    · subst a
      rcases cs with _ | ⟨b, _ | ⟨c, ds⟩⟩
      · rfl
      · rfl
      rw [based, ite_eq_right]
      intro lt
      exact h ⟨b, c, _, ds, rfl, hexDigit_iff.mpr ⟨Nat.lt_of_lt_of_le lt (base_bound b), rfl⟩, lt⟩
    · simp [number, ha, decNumber]

private theorem number_sound {c cs} (hc : c.isDigit = true) :
    ∃ xs rest n, c :: cs = xs ++ rest ∧ NumberSyntax xs rest n ∧
      number (c :: cs) = (.literal (.num (String.ofList xs) n), xs, rest) := by
  by_cases hp : RadixPrefix (c :: cs)
  · obtain ⟨b, d, v, tail, he, hd, lt⟩ := hp
    cases he
    obtain ⟨_, rfl⟩ := hexDigit_iff.mp hd
    rw [based, ite_eq_left lt]
    obtain ⟨hv, hf⟩ := (numeral_run (base_bound b)).mpr ⟨run_max (fun x => digit x < radix b) (d :: tail), rfl⟩
    simp only [List.takeWhile_cons, List.dropWhile_cons, decide_eq_true lt, ↓reduceIte] at hv hf
    exact ⟨_, _, _, by simp, .prefixed (by simp) hv hf, rfl⟩
  · rw [dec_of_no hp]
    obtain ⟨hv, hf⟩ := decimal_run.mpr ⟨run_max Char.isDigit (c :: cs), rfl⟩
    exact ⟨_, _, _, List.takeWhile_append_dropWhile.symm, .dec (by simp [hc]) hv hf (by simpa), rfl⟩

private theorem number_read {xs rest n} (h : NumberSyntax xs rest n) :
    number (xs ++ rest) = (.literal (.num (String.ofList xs) n), xs, rest) := by
  cases h with
  | dec _ hv he hp =>
    obtain ⟨hm, rfl⟩ := decimal_run.mp ⟨hv, he⟩
    simp only [dec_of_no hp, decNumber, (run_split hm).1, (run_split hm).2]
  | @prefixed b xs rest n hn hv he =>
    obtain ⟨hm, rfl⟩ := (numeral_run (base_bound b)).mp ⟨hv, he⟩
    cases xs with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨ha, hb⟩ := hm
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨hl, hr⟩ := run_split (show Run _ ds rest from ⟨ha.2, hb⟩)
      simp only [List.cons_append, based, ha.1, ↓reduceIte, hl, hr]

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
