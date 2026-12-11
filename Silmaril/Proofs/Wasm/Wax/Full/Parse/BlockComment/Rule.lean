module

public import Silmaril.Wasm.Wax.Full.Parse.BlockComment.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex

variable {cs : Array Char} {i : Nat}

private theorem unchanged {α β : Type} (f : α → β → α) (xs : List β) (a : α)
    (h : ∀ x ∈ xs, f a x = a) : xs.foldl f a = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, h x (by simp)]
    exact ih fun y hy => h y (by simp [hy])

/-- The fixed table includes slash operators. None can extend this opener. -/
private theorem fixed (h : cs[i]? = some '/') (k : cs[i+1]? = some '*')
    {s : String} {t : Token} (mem : (s,t) ∈ fixedTokens) {n : Nat}
    (hit : ruleMatch cs i (.fixed s t) = some n) : n ≤ 2 := by
  have table : fixedTokens.all (fun p =>
      decide (p.1.toList.length ≤ 2) || p.1.toList[0]? != some '/' ||
        p.1.toList[1]? != some '*') = true := by decide
  have bound := List.all_eq_true.mp table (s,t) mem
  simp only [ruleMatch, Re.lit] at hit
  split at hit
  · rename_i all
    simp at hit
    subst n
    apply Nat.le_of_not_gt
    intro long
    have a := List.all_eq_true.mp all 0 (List.mem_range.mpr (by omega))
    have b := List.all_eq_true.mp all 1 (List.mem_range.mpr (by omega))
    simp [h,k] at a b
    simp [a.symm,b.symm, Nat.not_le.mpr long] at bound
  · cases hit

public theorem best (h : cs[i]? = some '/') (k : cs[i+1]? = some '*') :
    Lex.best cs i = some (.blockComment,2) := by
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp h
  have ws : ruleMatch cs i .white = none := by
    have stop : runLen.go (fun c => c == ' ' || c == '\t') cs i 0 = 0 := by
      rw [runLen.go]
      simp [hi, eq]
    simp [ruleMatch, runLen, stop]
  have digit : Re.sat isDigit cs i = [] := by simp [Re.sat, hi, eq, show isDigit '/' = false by decide]
  have lit (s : String) (hs : s.toList[0]? ≠ some '/') (pos : 0 < s.toList.length) :
      Re.lit s cs i = [] := by
    simp only [Re.lit]
    split
    · rename_i hit
      have := List.all_eq_true.mp hit 0 (List.mem_range.mpr pos)
      simp [h, Ne.symm hs] at this
    · rfl
  have num0 : num cs i = [] := by simp [num, Re.seq, digit]
  have int0 : ruleMatch cs i .int = none := by
    simp [ruleMatch, int, Re.longest, Re.alt, Re.seq, num0, lit "0x" (by decide) (by decide)]
  have float0 : ruleMatch cs i .float = none := by
    simp [ruleMatch, float, decfloat, hexfloat, Re.longest, Re.alt, Re.seq, num0,
      lit "0x" (by decide) (by decide), lit "nan:0x" (by decide) (by decide)]
  unfold Lex.best rules
  rw [List.foldl_append, List.foldl_append]
  have keep (r : Rule) (hr : r ∈ fixedTokens.map (fun p => Rule.fixed p.1 p.2))
      {n : Nat} (hit : ruleMatch cs i r = some n) : n ≤ 2 := by
    obtain ⟨⟨s,t⟩,mem,rfl⟩ := List.mem_map.mp hr
    exact fixed h k mem hit
  conv =>
    lhs
    arg 2
    arg 2
    simp only [List.foldl_cons, List.foldl_nil, ws]
    simp [ruleMatch, h, k]
  rw [unchanged _ (fixedTokens.map _) (some (Rule.blockComment,2)) ?_]
  · simp only [List.foldl_cons, List.foldl_nil, int0, float0]
    simp [ruleMatch, eq, hi, Nat.ne_of_lt hi, show idStart '/' = false by decide,
      lit "'\\u{" (by decide) (by decide)]
  · intro r hr
    cases hit : ruleMatch cs i r with
    | none => rfl
    | some n => simp [Nat.not_lt.mpr (keep r hr hit)]

end Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment
