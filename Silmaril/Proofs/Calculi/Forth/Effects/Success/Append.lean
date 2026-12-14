module

public import Silmaril.Proofs.Calculi.Forth.Effects.Success.Frames

public section

namespace Silmaril.Calculi.Forth.Effects.Proofs

variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {n i j : Nat} {xs ys : Code A N P} {s u t : Store A W}

private theorem positive (d : Derives rules rel n xs s t) : 0 < n := by
  cases d <;> omega

theorem successPos (h : Succeeds rules rel n xs s t) : 0 < n :=
  positive (succeedsIff.mp h)

theorem successNonempty (h : Succeeds rules rel n xs s t) (hne : xs ≠ []) : 1 < n := by
  cases succeedsIff.mp h with
  | nil => contradiction
  | lit d | prim _ d | call _ _ d | branch _ _ d => have := positive d; omega

/-- Extend just the tail at each call or branch, leaving the callee unchanged. -/
private theorem join (d : Derives rules rel i xs s u) (e : Derives rules rel j ys u t) :
    Derives rules rel (i + (j - 1)) (xs ++ ys) s t := by
  induction d with
  | nil =>
    have := positive e
    rw [show 1 + (j - 1) = j by omega]
    exact e
  | lit _ ih =>
    rw [Nat.add_right_comm]
    exact .lit (ih e)
  | prim h _ ih =>
    rw [Nat.add_right_comm]
    exact .prim h (ih e)
  | call h body _ _ ih =>
    rw [Nat.add_assoc]
    exact .call h body (ih e)
  | branch h body _ _ ih =>
    rw [Nat.add_assoc]
    exact .branch h body (ih e)

private theorem split (d : Derives rules rel n (xs ++ ys) s t) :
    ∃ i j u, Derives rules rel i xs s u ∧ Derives rules rel j ys u t ∧ n + 1 = i + j := by
  induction xs generalizing n s with
  | nil => exact ⟨1, n, s, .nil s, d, by omega⟩
  | cons w ws ih =>
    cases d with
    | lit tail =>
      obtain ⟨i, j, u, d, e, cost⟩ := ih tail
      exact ⟨_, j, u, .lit d, e, by omega⟩
    | prim h tail =>
      obtain ⟨i, j, u, d, e, cost⟩ := ih tail
      exact ⟨_, j, u, .prim h d, e, by omega⟩
    | call h body tail =>
      obtain ⟨i, j, u, d, e, cost⟩ := ih tail
      exact ⟨_, j, u, .call h body d, e, by omega⟩
    | branch h body tail =>
      obtain ⟨i, j, u, d, e, cost⟩ := ih tail
      exact ⟨_, j, u, .branch h body d, e, by omega⟩

theorem appendIff : Succeeds rules rel n (xs ++ ys) s t ↔
    ∃ i j u, Succeeds rules rel i xs s u ∧ Succeeds rules rel j ys u t ∧ n + 1 = i + j := by
  simp only [succeedsIff]
  refine ⟨split, ?_⟩
  rintro ⟨i, j, u, d, e, cost⟩
  have := positive e
  rw [show n = i + (j - 1) by omega]
  exact join d e

end Silmaril.Calculi.Forth.Effects.Proofs
