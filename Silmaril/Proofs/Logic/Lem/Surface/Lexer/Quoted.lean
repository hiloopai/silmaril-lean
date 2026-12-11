module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Position
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Runs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Literals

/-! # Partitioning a quoted body at its closing delimiter or first failure -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

private theorem no_code {cs} : escape cs = none ↔ ¬ ∃ e n, EscapeCode e n ∧ e <+: cs := by
  constructor
  · rintro h ⟨e, n, he, tail, rfl⟩
    rw [escape_complete he] at h
    contradiction
  · intro h
    cases he : escape cs with
    | none => rfl
    | some pair =>
      obtain ⟨n, k⟩ := pair
      exact (h ⟨_, _, escape_spec he, List.take_prefix ..⟩).elim

private theorem broken_read {start p tail d} (h : BrokenBody start p tail d)
    (raw : String) (buf : ByteArray) (k : Nat) (hk : tail.length ≤ k) :
    stringBody start p raw buf k tail = .error d := by
  cases h with
  | eof => cases k <;> rfl
  | @invalid cs he hw =>
    cases k with
    | zero => simp at hk
    | succ k =>
      by_cases hn : ∃ c xs, cs = '\n' :: c :: xs
      · obtain ⟨c, xs, rfl⟩ := hn
        have hh : ws c = false := hw c ⟨xs, rfl⟩
        rw [stringBody]
        simp only [no_code.mpr he, hh, Bool.false_eq_true, ↓reduceIte, after_by]; rfl
      · rw [stringBody]
        · simp only [no_code.mpr he, after_by]; rfl
        · exact fun c xs he => hn ⟨c, xs, he⟩
  | large he hn =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.cons_append]
      rw [stringBody]
      · simp only [escape_complete he, hn, ↓reduceIte, List.take_left, after_by]; rfl
      · intro c tail hh
        exact escape_not_lf he _ (by rw [hh]; rfl)

private theorem broken_string {p xs ys bs tail d} (h : StringBody xs ys bs)
    (hd : BrokenBody p (after p ('"' :: xs)) tail d) (k : Nat) (hk : (xs ++ tail).length ≤ k) :
    stringLit p (advance p '"') k (xs ++ tail) = .error d := by
  have hr : tail.head?.any ws = false := by cases hd <;> rfl
  rw [after_by] at hd
  simp only [List.length_append] at hk
  obtain ⟨j, hj, he⟩ := body_prefix h tail hr p (advance p '"') "" .empty k (by omega)
  change BrokenBody p (advanceBy (advance p '"') xs) tail d at hd
  rw [stringLit, he, broken_read hd _ _ j (by omega)]; rfl

private theorem closed_string {xs ys bs} (h : StringBody xs ys bs) (p : Position)
    (rest : List Char) (k : Nat) (hk : xs.length < k) :
    stringLit p (advance p '"') k (xs ++ '"' :: rest) =
      let q := after p ('"' :: xs ++ ['"'])
      match String.fromUTF8? bs.toByteArray with
      | some s => .ok (.str (String.ofList ys) s, q, rest)
      | none => .error ⟨⟨p, q⟩, "string literal is not valid UTF-8"⟩ := by
  rw [stringLit, body_complete h _ _ _ _ k hk rest, after_by]
  simp [advanceBy, bind, Except.bind]
  rfl

-- Every body has a valid prefix followed by its closing quote or a specific fault.
private def Splits (cs : List Char) : Prop :=
  ∃ xs ys bs tail, cs = xs ++ tail ∧ StringBody xs ys bs ∧
    (tail.head? = some '"' ∨ ∀ start p, ∃ d, BrokenBody start p tail d)

private theorem splits (cs : List Char) : Splits cs := by
  cases cs with
  | nil => exact ⟨[], _, _, [], rfl, .nil, .inr (fun _ _ => ⟨_, .eof⟩)⟩
  | cons c cs =>
    by_cases hq : c = '"'
    · subst c; exact ⟨[], _, _, _, rfl, .nil, .inl rfl⟩
    by_cases hb : c = '\\'
    · subst c
      by_cases hs : ∃ c, ['\n', c] <+: cs ∧ horizontal c = true
      · obtain ⟨c, ⟨ds, rfl⟩, hc⟩ := hs
        obtain ⟨xs, ys, bs, tail, he, hd, stop⟩ := splits (ds.dropWhile ws)
        have hw : (c :: ds.takeWhile ws).all ws := by
          rw [List.all_cons, Bool.and_eq_true]; exact ⟨hc, List.all_takeWhile⟩
        refine ⟨_, _, _, tail, ?_, .splice (by simp) hw (splice_end ⟨tail, he.symm⟩) hd, stop⟩
        simp [← he]
      · cases he : escape cs with
        | none =>
          have hw : ∀ c, ['\n', c] <+: cs → horizontal c = false :=
            fun c hp => Bool.eq_false_iff.mpr (fun hh => hs ⟨c, hp, hh⟩)
          exact ⟨[], _, _, _, rfl, .nil, .inr (fun _ _ => ⟨_, .invalid (no_code.mp he) hw⟩)⟩
        | some pair =>
          obtain ⟨n, k⟩ := pair
          have hd := escape_spec he
          by_cases hn : n ≤ 255
          · obtain ⟨xs, ys, bs, tail, eq, hd', stop⟩ := splits (cs.drop k)
            exact ⟨_, _, _, tail, by simp [← eq], .escape hd hn hd', stop⟩
          · refine ⟨[], _, _, _, rfl, .nil, .inr (fun p q => ?_)⟩
            rw [← List.take_append_drop k cs]
            exact ⟨_, .large hd (by omega)⟩
    · obtain ⟨xs, ys, bs, tail, rfl, hd, stop⟩ := splits cs
      exact ⟨_, _, _, tail, rfl, .plain hq hb hd, stop⟩
termination_by cs.length
decreasing_by
  · have h := congrArg List.length (List.takeWhile_append_dropWhile (p := ws) (l := ds))
    subst_vars; simp only [List.length_append, List.length_cons] at *; omega
  · simp only [List.length_drop, List.length_cons]; omega
  · simp

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
