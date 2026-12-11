module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Position
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Runs

/-! # Balanced comment prefixes and LF-terminated line directives -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

private theorem advance_pair (p : Position) (c d : Char) (xs : List Char) :
    advanceBy (advanceBy p [c, d]) xs = advanceBy p (c :: d :: xs) := rfl

private theorem balance_read {rest n xs m} (h : Balance rest n xs m) (start p : Position)
    (hn : 0 < n) (hm : m = 0 ∨ rest = []) :
    comment start p n (xs ++ rest) =
      if m = 0 then .ok (advanceBy p xs, rest) else .error ⟨⟨start, advanceBy p xs⟩, "unterminated comment"⟩ := by
  induction h generalizing p with
  | nil =>
    rcases hm with rfl | rfl
    · omega
    · simp [comment, advanceBy, Nat.ne_of_gt hn]
  | enter _ ih =>
    simp only [List.cons_append, comment]
    rw [ih _ (by omega) hm, advance_pair]
  | @leave n xs m h ih =>
    cases n with
    | zero => cases h; simp [comment]
    | succ n =>
      simp only [List.cons_append, comment]
      simp only [beq_iff_eq, show n + 1 + 1 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih _ (by omega) hm, advance_pair]
  | text ho hc _ ih =>
    simp only [List.cons_append]
    rw [comment, ih _ hn hm]
    · rfl
    · rintro tail rfl he; exact ho ⟨tail, by simp [he]⟩
    · rintro tail rfl he; exact hc ⟨tail, by simp [he]⟩

private theorem balance_sound (start p : Position) (n : Nat) (cs : List Char) (hn : 0 < n) :
    ∃ xs rest m, cs = xs ++ rest ∧ Balance rest n xs m ∧ (m = 0 ∨ rest = []) := by
  fun_induction comment start p n cs
  · exact ⟨[], [], _, rfl, .nil, .inr rfl⟩
  · rename_i n _ ih
    obtain ⟨xs, rest, m, rfl, hb, hm⟩ := ih (by omega)
    cases n with
    | zero => omega
    | succ n => exact ⟨_, _, _, rfl, .enter hb, hm⟩
  · rename_i h
    cases eq_of_beq h
    exact ⟨_, _, _, rfl, .leave .nil, .inl rfl⟩
  · rename_i n _ _ h ih
    simp only [beq_iff_eq] at h
    obtain ⟨xs, rest, m, rfl, hb, hm⟩ := ih (by omega)
    cases n with
    | zero => omega
    | succ n => exact ⟨_, _, _, rfl, .leave hb, hm⟩
  · rename_i n _ _ ho hc ih
    obtain ⟨xs, rest, m, rfl, hb, hm⟩ := ih hn
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨_, _, _, rfl, .text ?_ ?_ hb, hm⟩ <;>
        rintro ⟨ys, he⟩ <;> simp at he <;> grind

private theorem stop_lf (ok : Char → Bool) (hf : ok '\n' = false) (xs rest : List Char) :
    (xs ++ '\n' :: rest).takeWhile ok = xs.takeWhile ok ∧
    (xs ++ '\n' :: rest).dropWhile ok = xs.dropWhile ok ++ '\n' :: rest := by
  induction xs with
  | nil => simp [hf]
  | cons c xs ih => cases hc : ok c <;> simp [hc, ih]

private theorem line_drop {xs : List Char} (h : xs.all lineChar) (ok : Char → Bool) :
    (xs.dropWhile ok).all lineChar := by
  rw [← List.takeWhile_append_dropWhile (p := ok) (l := xs), List.all_append, Bool.and_eq_true] at h
  exact h.2

private theorem directive_eval (p : Position) (xs rest : List Char) (ha : xs.all lineChar) :
    lineDirective p (xs ++ '\n' :: rest) =
      let body := xs.dropWhile ws
      let ds := body.takeWhile Char.isDigit
      if ds = [] then none else
        some (⟨directiveFile p.file (body.dropWhile Char.isDigit),
          p.offset + byteSize ('#' :: xs ++ ['\n']), digits 10 ds, 1⟩, rest) := by
  let notes := (xs.dropWhile ws).dropWhile Char.isDigit
  have he := run_split (rest := '\n' :: rest) (show Run lineChar xs _ from ⟨ha, rfl⟩)
  have hf := (run_split (rest := '\n' :: rest)
    (show Run lineChar (notes.dropWhile ws) _ from ⟨line_drop (line_drop (line_drop ha _) _) _, rfl⟩)).1
  unfold lineDirective
  dsimp only
  simp only [(stop_lf ws rfl _ _).2, (stop_lf Char.isDigit rfl _ _).1, (stop_lf Char.isDigit rfl _ _).2]
  unfold lineChar at he hf
  dsimp only [notes] at hf
  simp only [he.1, he.2, hf, offset_by, guard]
  by_cases hv : ((xs.dropWhile ws).takeWhile Char.isDigit) = []
  · simp [hv]
  · simp [hv, directiveFile, show horizontal = ws from rfl, Nat.add_assoc, show '\n'.utf8Size = 1 from rfl]
    rfl

private theorem directive_sound {p cs q rest} (h : lineDirective p cs = some (q, rest)) :
    Directive p cs q rest := by
  have he : cs.dropWhile lineChar = '\n' :: rest := by
    unfold lineDirective at h
    simp only [guard] at h
    split at h <;> try contradiction
    dsimp at h
    split at h <;> cases h
    assumption
  have ha := (run_max lineChar cs).1
  have eq := List.takeWhile_append_dropWhile (p := lineChar) (l := cs)
  rw [he] at eq
  generalize cs.takeWhile lineChar = xs at *
  subst cs
  rw [directive_eval p xs rest ha] at h
  dsimp only at h
  split at h <;> cases h
  rename_i hn
  let body := xs.dropWhile ws
  obtain ⟨hd, hf⟩ := decimal_run.mpr ⟨run_max Char.isDigit body, rfl⟩
  have hv := Directive.line (p := p) (rest := rest) (run_max ws xs).1 hn hd hf (line_drop (line_drop ha _) _)
  simpa only [body, List.cons_append, List.append_assoc, List.takeWhile_append_dropWhile] using hv

private theorem directive_read {p cs q rest} (h : Directive p cs q rest) :
    lineDirective p cs = some (q, rest) := by
  cases h with
  | @line spaces ds notes rest n hs hn hd he ht =>
    obtain ⟨hv, rfl⟩ := decimal_run.mp ⟨hd, he⟩
    have hh : Run ws spaces (ds ++ notes) := by
      refine ⟨hs, ?_⟩
      cases ds with
      | nil => contradiction
      | cons c cs =>
        have hc : c.isDigit := List.all_eq_true.mp hv.1 c (by simp)
        change ws c = false
        simp [ws]; constructor <;> rintro rfl <;> contradiction
    have ha : (spaces ++ ds ++ notes).all lineChar := by
      simp only [List.all_append, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ht⟩
      · apply List.all_eq_true.mpr; intro c hc
        have := List.all_eq_true.mp hs c hc
        simp [horizontal] at this
        rcases this with rfl|rfl <;> rfl
      · apply List.all_eq_true.mpr; intro c hc
        have := List.all_eq_true.mp hv.1 c hc
        simp [lineChar]; constructor <;> rintro rfl <;> contradiction
    rw [directive_eval p _ rest ha]
    simp only [List.append_assoc, (run_split hh).2, (run_split hv).1, (run_split hv).2, hn, ↓reduceIte, List.cons_append]

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
