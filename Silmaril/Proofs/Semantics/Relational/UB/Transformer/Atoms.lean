module

public import Silmaril.Semantics.Relational.UB.Transformer.Defs
public import Mathlib.Order.Atoms

/-!
# Atomicity proofs for Catastrophic and its transformer shapes

Proof backing for `Transformer/Thms.lean`.

- `pure_isAtom`: `Catastrophic.pure a = ↑{a}` is an atom in `WithTop (Set α)`.
- `reader_pure_not_isAtom`: `Reader.pure a : ρ → Catastrophic α` is not an atom
  when `ρ` is nontrivial.
- `state_pure_not_isAtom`: `State.pure a : σ → Catastrophic (α × σ)` is not an
  atom when `σ` is nontrivial.
-/

public section

namespace Silmaril.Proofs.Relational.UB.Transformer

open Silmaril.Relational.UB

variable {α ρ σ ε : Type*}

/-- `Catastrophic.pure a = ↑{a}` is an atom: strictly above ⊥ = ↑∅, with no
element strictly between. -/
theorem pure_isAtom (a : α) : IsAtom (Catastrophic.pure a) := by
  constructor
  · -- pure a ≠ ⊥: {a} ≠ ∅
    intro h
    exact Set.singleton_ne_empty a (WithTop.coe_injective h)
  · -- ∀ b < pure a, b = ⊥
    intro b hb
    cases b using WithTop.recTopCoe with
    | top =>
      -- ⊤ < ↑{a} is impossible: ⊤ is the maximum
      exact absurd (hb.trans_le le_top) (lt_irrefl _)
    | coe s =>
      -- (↑s : WithTop (Set α)) < ↑{a}  ↔  s ⊂ {a}
      have hlt : s < ({a} : Set α) := WithTop.coe_lt_coe.mp hb
      -- s ⊂ {a}: s ⊆ {a} and s ≠ {a} implies s = ∅
      have heq : s = ∅ := by
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hxs⟩
        · rfl
        · exfalso
          have hxa : x = a := Set.mem_singleton_iff.mp (hlt.le hxs)
          rw [hxa] at hxs
          exact hlt.ne (le_antisymm hlt.le (Set.singleton_subset_iff.mpr hxs))
      -- ↑∅ = ⊥ in WithTop (Set α)
      rw [heq]; rfl

/-- In a nontrivial environment type `ρ`, `Reader.pure a : ρ → Catastrophic α`
is **not** an atom under the pointwise order.

The witness `f` returns `Catastrophic.pure a` at a fixed `r₁` and `⊥` at a
distinct `r₂`, lying strictly between ⊥ and `Reader.pure a`. -/
theorem reader_pure_not_isAtom [Nontrivial ρ] (a : α) :
    ¬ IsAtom (Reader.pure a : ρ → Catastrophic α) := by
  obtain ⟨r₁, r₂, hne⟩ := @exists_pair_ne ρ _
  rintro ⟨_, hatom⟩
  haveI : DecidableEq ρ := Classical.decEq ρ
  -- Build the witness: pure a at r₁, ⊥ elsewhere
  let f : ρ → Catastrophic α := fun r => if r = r₁ then Catastrophic.pure a else ⊥
  -- f ≠ ⊥
  have hf_ne_bot : f ≠ ⊥ := by
    intro h
    have hbot := congr_fun h r₁
    simp only [f, ite_eq_left rfl, Pi.bot_apply] at hbot
    exact (pure_isAtom a).1 hbot
  -- f ≤ Reader.pure a pointwise
  have hf_le : f ≤ Reader.pure a := fun r => by
    simp only [f, Reader.pure]
    split_ifs with h
    · exact le_refl _
    · exact bot_le
  -- f < Reader.pure a (not equal: f r₂ = ⊥ ≠ Catastrophic.pure a)
  have hf_lt : f < Reader.pure a :=
    lt_of_le_of_ne hf_le fun h => by
      have := congr_fun h r₂
      simp only [f, Reader.pure, ite_eq_right hne.symm] at this
      exact (pure_isAtom a).1 this.symm
  -- The atom condition forces f = ⊥
  have hf_eq : f = ⊥ := hatom f hf_lt
  -- Contradiction: f r₁ = Catastrophic.pure a ≠ ⊥
  have := congr_fun hf_eq r₁
  simp only [f, ite_eq_left rfl, Pi.bot_apply] at this
  exact (pure_isAtom a).1 this

/-- In a nontrivial state type `σ`, `State.pure a : σ → Catastrophic (α × σ)`
is **not** an atom under the pointwise order. -/
theorem state_pure_not_isAtom [Nontrivial σ] (a : α) :
    ¬ IsAtom (State.pure a : σ → Catastrophic (α × σ)) := by
  obtain ⟨s₁, s₂, hne⟩ := @exists_pair_ne σ _
  rintro ⟨_, hatom⟩
  haveI : DecidableEq σ := Classical.decEq σ
  let f : σ → Catastrophic (α × σ) := fun s => if s = s₁ then Catastrophic.pure (a, s) else ⊥
  have hf_ne_bot : f ≠ ⊥ := by
    intro h
    have := congr_fun h s₁
    simp only [f, ite_eq_left rfl, Pi.bot_apply] at this
    exact (pure_isAtom (a, s₁)).1 this
  have hf_le : f ≤ State.pure a := fun s => by
    simp only [f, State.pure]
    split_ifs with h
    · subst h; exact le_refl _
    · exact bot_le
  have hf_lt : f < State.pure a :=
    lt_of_le_of_ne hf_le fun h => by
      have := congr_fun h s₂
      simp only [f, State.pure, ite_eq_right hne.symm] at this
      exact (pure_isAtom (a, s₂)).1 this.symm
  have hf_eq : f = ⊥ := hatom f hf_lt
  have := congr_fun hf_eq s₁
  simp only [f, ite_eq_left rfl, Pi.bot_apply] at this
  exact (pure_isAtom (a, s₁)).1 this

end Silmaril.Proofs.Relational.UB.Transformer
