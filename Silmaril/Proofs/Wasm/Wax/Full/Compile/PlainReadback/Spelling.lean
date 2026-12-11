module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback

open Silmaril Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full.PlainReadback

private theorem lex {cs : Chars} {ts : List Tok} (h : Spelling cs ts) :
    ∀ n > cs.length, lexGoFull .core3 n cs = some ts := by
  induction h <;> intro n hn <;>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  case nil => rfl
  all_goals rw [List.length_cons] at hn
  case space hs _ ih => simp [lexGoFull, hs, ih n (by omega)]
  case left h₁ h₂ _ ih => simp [lexGoFull, IsSpaceChar, h₁, h₂, ih n (by omega)]
  case right ih => simp [lexGoFull, IsSpaceChar, ih n (by omega)]
  case word c cs tail rest ts hc hq hr hf _ ih =>
    have hs : ¬ IsSpaceChar c := by
      intro hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [IsIdChar] at hc
    have h₁ : c ≠ ';' := by rintro rfl; simp [IsIdChar] at hc
    have h₂ : c ≠ '(' := by rintro rfl; simp [IsIdChar] at hc
    have h₃ : c ≠ ')' := by rintro rfl; simp [IsIdChar] at hc
    have h₄ : c ≠ '"' := by rintro rfl; simp [IsIdChar] at hc
    have hl := congrArg List.length (idRun_append cs)
    simp only [hr, List.length_append] at hl
    simp [lexGoFull, hs, h₁, h₂, h₃, h₄, hq, hc, hr, hf, ih n (by omega)]
  case str hr hb hf _ ih =>
    have hl := congrArg List.length (fullStrBody?_sound hr).1
    simp only [List.length_append, List.length_cons] at hl
    simp [lexGoFull, IsSpaceChar, hr, hf, ih n (by omega)]
    exact hb
  case quoted q hq hr hf _ ih =>
    have hl := congrArg List.length q.split
    simp only [List.length_append] at hl
    simp [lexGoFull, IsSpaceChar, hq, hr, hf, ih n (by omega)]
  case annotation a ha hr _ ih =>
    have hl := congrArg List.length a.split
    simp only [List.length_append] at hl
    simp [lexGoFull, IsSpaceChar, ha, hr, ih n (by omega)]

private theorem bracket (n : Nat) {ts : List Tok} {xs : List SExp} (h : Trees ts xs)
    (hn : ts.length < n) (rest : List Tok) (hr : rest = [] ∨ rest.head? = some .rp) :
    treesGo n (ts ++ rest) = some (xs, rest) := by
  induction n generalizing ts xs rest with
  | zero => omega
  | succ n ih =>
    cases h with
    | nil =>
      cases rest with
      | nil => rfl
      | cons t r => simp at hr; subst t; rfl
    | @cons a b x ys ha hb =>
      cases ha with
      | atom =>
        simp only [List.length_append, List.length_cons, List.length_nil] at hn
        simp [treesGo, ih hb (by omega) rest hr]
      | @list inner zs hi =>
        simp only [List.length_append, List.length_cons, List.length_nil] at hn
        simp only [List.cons_append, List.append_assoc, List.nil_append, treesGo,
          ih hi (by omega) (.rp :: (b ++ rest)) (Or.inr rfl), ih hb (by omega) rest hr,
          Option.map_some]

theorem reading {s : String} {ts : List Tok} {xs : List SExp} (h : Spelling s.toList ts)
    (ht : Trees ts xs) : Silmaril.Wasm.Wax.Full.Wat.coreReading s = some (doc xs) := by
  have hl := lex h (s.toList.length + 1) (by omega)
  have hb := bracket (ts.length + 1) ht (by omega) [] (Or.inl rfl)
  rw [List.append_nil] at hb
  unfold Silmaril.Wasm.Wax.Full.Wat.coreReading sexpWatFullExec?
  split
  · exact congrArg some (sexpWat_functional .core3 (sexpWat_of_byteExec ‹_›)
      ⟨ts, lexGoFull_sound _ _ _ _ hl, xs, ht, rfl⟩)
  · simp [hl, bracketExec?, treesExec?, hb]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback
