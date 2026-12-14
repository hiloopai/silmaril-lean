module

public import Silmaril.Proofs.Calculi.Forth.Effects.Success.Frames

public section

namespace Silmaril.Calculi.Forth.Effects.Proofs

variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {n : Nat} {ws : Code A N P} {s t : Store A W}

theorem nilIff : Succeeds rules rel n [] s t ↔ n = 1 ∧ t = s := by
  rw [succeedsIff]
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem litIff {a : A} : Succeeds rules rel n (.lit a :: ws) s t ↔
    ∃ i, Succeeds rules rel i ws ⟨a :: s.stack, s.world⟩ t ∧ n = i + 1 := by
  simp only [succeedsIff]
  constructor
  · intro h; cases h with | lit d => exact ⟨_, d, rfl⟩
  · rintro ⟨_, d, rfl⟩; exact .lit d

theorem primIff {p : P} : Succeeds rules rel n (.prim p :: ws) s t ↔
    ∃ i u, rel p s (.ok u) ∧ Succeeds rules rel i ws u t ∧ n = i + 1 := by
  simp only [succeedsIff]
  constructor
  · intro h; cases h with | prim hp d => exact ⟨_, _, hp, d, rfl⟩
  · rintro ⟨_, _, hp, d, rfl⟩; exact .prim hp d

theorem callIff {x : N} : Succeeds rules rel n (.call x :: ws) s t ↔
    ∃ body i j u, rules.dict x = some body ∧ Succeeds rules rel i body s u ∧
      Succeeds rules rel j ws u t ∧ n = 1 + i + j := by
  simp only [succeedsIff]
  constructor
  · intro h; cases h with | call hd d e => exact ⟨_, _, _, _, hd, d, e, rfl⟩
  · rintro ⟨_, _, _, _, hd, d, e, rfl⟩; exact .call hd d e

theorem branchIff {y z : N} : Succeeds rules rel n (.branch y z :: ws) s t ↔
    ∃ a stack i j u, s.stack = a :: stack ∧
      Succeeds rules rel i [.call (if rules.test a then y else z)] ⟨stack, s.world⟩ u ∧
      Succeeds rules rel j ws u t ∧ n = 1 + i + j := by
  simp only [succeedsIff]
  constructor
  · intro h; cases h with | branch pop d e => exact ⟨_, _, _, _, _, pop, d, e, rfl⟩
  · rintro ⟨_, _, _, _, _, pop, d, e, rfl⟩; exact .branch pop d e

theorem branchBodyIff {y z : N} : Succeeds rules rel n (.branch y z :: ws) s t ↔
    ∃ a stack body i j u, s.stack = a :: stack ∧
      rules.dict (if rules.test a then y else z) = some body ∧
      Succeeds rules rel i body ⟨stack, s.world⟩ u ∧ Succeeds rules rel j ws u t ∧
      n = 3 + i + j := by
  rw [branchIff]
  constructor
  · rintro ⟨a, stack, k, j, u, pop, h, tail, cost⟩
    obtain ⟨body, i, l, v, hd, d, e, hk⟩ := callIff.mp h
    obtain ⟨rfl, rfl⟩ := nilIff.mp e
    exact ⟨a, stack, body, i, j, _, pop, hd, d, tail, by omega⟩
  · rintro ⟨a, stack, body, i, j, u, pop, hd, d, tail, cost⟩
    refine ⟨a, stack, 1 + i + 1, j, u, pop, ?_, tail, by omega⟩
    exact callIff.mpr ⟨body, i, 1, u, hd, d, nilIff.mpr ⟨rfl, rfl⟩, rfl⟩

end Silmaril.Calculi.Forth.Effects.Proofs
