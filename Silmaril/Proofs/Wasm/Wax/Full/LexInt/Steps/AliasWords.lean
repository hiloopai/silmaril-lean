module

public import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps.AliasWords

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex

variable {cs : Array Char} {i : Nat} {post : List Char} {c : Char}

/-- The real follower guarantees that the cursor is in bounds. Recover the
prefix for the longest-match lemmas without restarting the lexer on a slice. -/
private theorem prefix_of_drop {x : List Char} (h : cs.toList.drop i = x ++ c :: post) :
    ∃ pre : List Char, pre.length = i ∧ cs.toList = pre ++ x ++ c :: post := by
  have len := congrArg List.length h
  simp only [List.length_drop, List.length_append, List.length_cons] at len
  refine ⟨cs.toList.take i, by rw [List.length_take]; omega, ?_⟩
  rw [List.append_assoc, ← h, List.take_append_drop]

public theorem type_rule (h : cs.toList.drop i = "type".toList ++ ' ' :: post) :
    best cs i = some (.fixed "type" .type_, 4) := by
  obtain ⟨pre, rfl, split⟩ := prefix_of_drop h
  exact best_fixed (c0 := 't') (rest := ['y','p','e']) rfl (by decide) split
    (by decide) (by decide) (by decide) (by decide)

public theorem equal_rule (h : cs.toList.drop i = '=' :: c :: post)
    (hc : c = ' ' ∨ c = 'i') : best cs i = some (.fixed "=" .equal, 1) := by
  obtain ⟨pre, rfl, split⟩ := prefix_of_drop (x := ['=']) h
  rcases hc with rfl | rfl <;>
    exact best_fixed (s := "=") rfl (by decide) split (by decide) (by decide) (by decide) (by decide)

public theorem i32_rule (h : cs.toList.drop i = "i32".toList ++ c :: post)
    (hc : c = ' ' ∨ c = ';') : best cs i = some (.ident, 3) := by
  obtain ⟨pre, rfl, split⟩ := prefix_of_drop h
  rcases hc with rfl | rfl <;>
    exact best_ident' (c0 := 'i') (rest := ['3','2']) split (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

private def Upper (d : Char) := 'A' ≤ d ∧ d ≤ 'Z'

private theorem plain {d : Char} (hd : Upper d) : PlainStart d = true := by
  have ne (c : Char) (hn : ¬ ('A' ≤ c ∧ c ≤ 'Z')) : d ≠ c := fun eq => hn (eq ▸ hd)
  have digit : '9' < d := by
    have lo := hd.1
    change 65 ≤ d.toNat at lo
    change 57 < d.toNat
    omega
  simp [PlainStart, isDigit, digit]
  repeat' apply And.intro
  all_goals exact ne _ (by decide)

/-- A single check of the keyword/punctuation table rules out ties and longer matches
for every uppercase initial, independently of the rest of the name. -/
private theorem no_head {p : String × Token} (hp : p ∈ fixedTokens) {d : Char}
    (hd : Upper d) : p.1.toList.head? ≠ some d := by
  have table : fixedTokens.all (fun p => match p.1.toList.head? with
      | some a => !('A' ≤ a && a ≤ 'Z')
      | none => true) = true := by decide
  intro eq
  have entry := List.all_eq_true.mp table p hp
  simp [eq, hd.1, hd.2] at entry

public theorem name_rule {x : List Char} (hne : x ≠ [])
    (upper : ∀ d ∈ x, 'A' ≤ d ∧ d ≤ 'Z') (h : cs.toList.drop i = x ++ c :: post)
    (hc : c = ' ' ∨ c = '=') : best cs i = some (.ident, x.length) := by
  obtain ⟨pre, rfl, split⟩ := prefix_of_drop h
  cases x with
  | nil => contradiction
  | cons d ds =>
    have hd : Upper d := upper d (by simp)
    apply best_ident' split (plain hd)
    · cases ds with
      | nil => rcases hc with rfl | rfl <;> decide
      | cons e es =>
        have he := upper e (by simp)
        simp
        intro eq; subst e; exact (by decide : ¬ ('A' ≤ '\\' ∧ '\\' ≤ 'Z')) he
    · simp [idStart, Identifier.asciiStart, hd.1, hd.2]
    · apply List.all_eq_true.mpr
      intro e he
      obtain ⟨ha, hz⟩ := upper e (by simp [he])
      simp [idCont, Identifier.asciiCont, Identifier.asciiStart, ha, hz]
    · rcases hc with rfl | rfl <;> decide
    · intro mem
      obtain ⟨p, hp, he⟩ := List.mem_map.mp mem
      apply no_head hp hd
      simp [he]
    · unfold NoLonger
      apply List.all_eq_true.mpr
      intro p hp
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      right
      cases eq : ((d :: ds) ++ [c]).isPrefixOf p.1.toList with
      | false => rfl
      | true =>
        obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp eq
        exact (no_head hp hd (by rw [← hu]; rfl)).elim

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps.AliasWords
