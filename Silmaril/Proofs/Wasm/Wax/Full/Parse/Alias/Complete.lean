module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Thms
import Silmaril.Wasm.Wax.Full.Parse.Alias.Trivia.Thms
import Silmaril.Wasm.Wax.Full.LexInt.Steps.AliasWords.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias.Complete

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Alias
open Silmaril.Wasm.Wax.Full.LexInt.Steps.AliasWords

variable {arr : Array Char} {i w : Nat} {cs : List Char} {ts : List LToken} {fs : Module Loc}

/-- Discharge one gap and terminal, passing the exact suffix and cursor bound
on the original array to the continuation. -/
private theorem peel (x : List Char) {t : Token} (hi : i ≤ arr.size)
    (h : arr.toList.drop i = spaces w ++ (x ++ cs))
    (head : (x ++ cs).head? ≠ some ' ' ∧ (x ++ cs).head? ≠ some '\t')
    (hit : arr.toList.drop (i+w) = x ++ cs → Lex.best arr (i+w) = some (rule t,x.length))
    (next : i+w+x.length ≤ arr.size → arr.toList.drop (i+w+x.length) = cs →
      Winners arr (i+w+x.length) ts) :
    Winners arr i (⟨t, ⟨i+w,i+w+x.length⟩⟩ :: ts) := by
  have len := congrArg List.length h
  simp [spaces] at len
  have suffix : arr.toList.drop (i+w) = x ++ cs := by rw [← List.drop_drop, h]; simp [spaces]
  refine ⟨Trivia.gap hi h head.1 head.2, by simpa using hit suffix, next (by omega) ?_⟩
  rw [← List.drop_drop, suffix]; simp

private theorem semi (hi : i ≤ arr.size) (h : arr.toList.drop i = spaces w ++ ';' :: cs)
    (next : i+w+1 ≤ arr.size → arr.toList.drop (i+w+1) = cs → Winners arr (i+w+1) ts) :
    Winners arr i (⟨.semi, ⟨i+w,i+w+1⟩⟩ :: ts) := by
  apply (Trivia.winners_semi hi h).2
  have len := congrArg List.length h
  simp [spaces] at len
  apply next (by omega)
  rw [← List.drop_drop, ← List.drop_drop, h]; simp [spaces]

private theorem follower (n : Nat) (c : Char) (rest : List Char) :
    ∃ d tail, spaces n ++ c :: rest = d :: tail ∧ (d = ' ' ∨ d = c) := by
  cases n with
  | zero => exact ⟨c, rest, rfl, .inr rfl⟩
  | succ n => exact ⟨' ', spaces n ++ c :: rest, by simp [spaces, List.replicate_succ], .inl rfl⟩

public theorem winners (g : Source i cs ts fs) (hi : i ≤ arr.size)
    (h : arr.toList.drop i = cs) : Winners arr i ts := by
  induction g with
  | eof => exact Trivia.winners_eof hi h
  | semi _ _ _ ih => exact semi hi h ih
  | @decl rest ts fs i w u v y z x ne upper a b c d e ha hb hc hd he _ ih =>
    subst a b c d e
    simp only [List.append_assoc] at h
    refine peel "type".toList hi h (by simp) ?_ ?_
    · intro suffix
      rw [show spaces (u+1) = ' ' :: spaces u by simp [spaces, List.replicate_succ]] at suffix
      exact type_rule suffix
    intro hi h
    refine peel x hi h ?_ ?_ ?_
    · cases x with
      | nil => contradiction
      | cons f xs =>
        have hf := (upper f (by simp)).1
        simp; constructor <;> intro eq <;> subst f <;> simp at hf
    · intro suffix
      obtain ⟨ch, tail, eq, stop⟩ := follower v '=' (spaces y ++ ("i32".toList ++ (spaces z ++ ';' :: rest)))
      simp only [List.singleton_append, eq] at suffix
      exact name_rule ne upper suffix stop
    intro hi h
    refine peel ['='] hi h (by simp) ?_ ?_
    · intro suffix
      obtain ⟨ch, tail, eq, stop⟩ := follower y 'i' ('3' :: '2' :: (spaces z ++ ';' :: rest))
      simp only [show "i32".toList = ['i','3','2'] from rfl, List.cons_append, List.nil_append, eq] at suffix
      exact equal_rule suffix stop
    intro hi h
    refine peel "i32".toList hi h (by simp) ?_ ?_
    · intro suffix
      obtain ⟨ch, tail, eq, stop⟩ := follower z ';' rest
      rw [eq] at suffix
      exact i32_rule suffix stop
    intro hi h
    exact semi hi h ih

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias.Complete
