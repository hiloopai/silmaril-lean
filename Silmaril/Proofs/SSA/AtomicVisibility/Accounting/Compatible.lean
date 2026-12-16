module

public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Mass

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {p ρ z : APart A Fam Fml}

/-- At a free scheduler lock the part algebra counts zero held flags,
but the pool can still grant one. All other quantities are in the parts. -/
@[expose] noncomputable def capacity (a : A) (u : Axis Fam Fml) (z : APart A Fam Fml) : ℚ := by
  classical
  exact if u = .held then 1 else mass a u z

private theorem maps {β : Type} [NomCell A β] {x y : FMap A β}
    (both : ∀ a b c, x.val a = some b → y.val a = some c → ∃ d, Cell.cjoin b c d) :
    ∃ z, Join x y z := by
  classical
  have point : ∀ a, ∃ d, OJoin (x.val a) (y.val a) d := by
    intro a
    cases h : x.val a
    · exact ⟨_, OJoin.none_left _⟩
    cases e : y.val a
    · exact ⟨_, OJoin.none_right _⟩
    obtain ⟨d, j⟩ := both _ _ _ h e
    exact ⟨some d, j⟩
  choose f hf using point
  refine ⟨⟨x.dom ∪ y.dom, f, fun a => ?_⟩, hf⟩
  rw [Finset.mem_union, x.hdom, y.hdom, ne_eq (a := f a), (hf a).eq_none_iff, not_and_or]

private theorem overlaps {β : Type} [Nominal A β] {x y z : FMap A (Excl β)}
    (bound : ∀ a ∈ y.dom,
      (if a ∈ x.dom then 1 else 0 : ℚ) + (if a ∈ y.dom then 1 else 0) ≤
        if a ∈ z.dom then 1 else 0) : ∃ w, Join x y w := by
  refine maps fun a b c hx hy => ?_
  have h := bound a (FMap.mem_dom_of_eq_some hy)
  simp only [FMap.mem_dom_of_eq_some hx, FMap.mem_dom_of_eq_some hy, ↓reduceIte] at h
  split at h <;> linarith

private theorem names (ρ : APart A Fam Fml) :
    ρ.1.1.dom ∪ ρ.1.2.dom ∪ (ρ.2.1.dom ∪ (ρ.2.2.1.dom ∪ ρ.2.2.2.dom)) ⊆ supp (𝔸 := A) ρ := by
  obtain ⟨⟨m, a⟩, h, b, r⟩ := ρ
  rw [supp_prod, supp_prod, supp_prod, supp_prod]
  repeat' apply Finset.union_subset_union
  all_goals exact FMap.dom_subset_supp _

/-- The scalar tests suffice for compatibility in the exact product
algebra. No shape restriction on the old deposit or the new part. -/
theorem compatible (sub : Sub ρ z)
    (bound : ∀ a ∈ supp (𝔸 := A) ρ, ∀ u, mass a u p + mass a u ρ ≤ capacity a u z) :
    ∃ w, Join p ρ w := by
  classical
  have test := fun a ha => bound a (names ρ ha)
  simp only [Finset.mem_union] at test
  obtain ⟨m, hm⟩ := overlaps (x := p.1.1) (y := ρ.1.1) (z := z.1.1) fun a ha => by
    simpa [capacity, mass] using test a (.inl (.inl ha)) .heap
  obtain ⟨h, hh⟩ := overlaps (x := p.2.1) (y := ρ.2.1) (z := z.2.1) fun a ha => by
    simpa [capacity, mass] using test a (.inr (.inl ha)) .handle
  obtain ⟨r, hr⟩ := overlaps (x := p.2.2.2) (y := ρ.2.2.2) (z := z.2.2.2) fun a ha => by
    simpa [capacity, mass] using test a (.inr (.inr (.inr ha))) .run
  obtain ⟨f, j⟩ := sub
  obtain ⟨c, hc⟩ : ∃ w, Join p.1.2 ρ.1.2 w := by
    refine maps fun a b c eb ec => ?_
    have le := test a (.inl (.inr (FMap.mem_dom_of_eq_some ec)))
    obtain ⟨d, ed, fam, ts⟩ : ∃ d, z.1.2.val a = some d ∧ d.fam = c.fam ∧ d.t0 = c.t0 := by
      have k := (join_comm j).1.2 a
      rw [ec] at k
      cases e : f.1.2.val a <;> rw [e] at k
      · exact ⟨c, k, rfl, rfl⟩
      obtain ⟨d, hj, he⟩ := OJoin.some_some_iff.1 k
      exact ⟨d, he, hj.2.2.1, hj.2.2.2.1⟩
    have total := le .atomic
    have tag := le (.otherAtomic c.fam c.t0)
    simp [capacity, mass, eb, ec, ed, fam, ts] at total tag
    have ok : b.fam = c.fam ∧ b.t0 = c.t0 := by
      by_contra ne
      rw [ite_eq_right ne] at tag
      exact (not_le_of_gt b.pos) tag
    exact ⟨⟨_, b.fam, b.t0, add_pos b.pos c.pos, total.trans d.le⟩, ok.1, ok.2, rfl, rfl, rfl⟩
  obtain ⟨lk, hl⟩ : ∃ w, Join p.2.2.1 ρ.2.2.1 w := by
    refine maps fun a b c eb ec => ?_
    have le := test a (.inr (.inr (.inl (FMap.mem_dom_of_eq_some ec))))
    obtain ⟨d, ed, fml⟩ : ∃ d, z.2.2.1.val a = some d ∧ d.fml = c.fml := by
      have k := (join_comm j).2.2.1 a
      rw [ec] at k
      cases e : f.2.2.1.val a <;> rw [e] at k
      · exact ⟨c, k, rfl⟩
      obtain ⟨d, hj, he⟩ := OJoin.some_some_iff.1 k
      exact ⟨d, he, hj.2.1⟩
    have total := le .lock
    have tag := le (.otherLock c.fml)
    have flag := le .held
    simp [capacity, mass, eb, ec, ed, fml] at total tag flag
    have ok : b.fml = c.fml := by
      by_contra ne
      rw [ite_eq_right ne] at tag
      exact (not_le_of_gt b.pos) tag
    have one : ¬ (b.held = true ∧ c.held = true) := by
      rintro ⟨hb, hc⟩
      simp [hb, hc] at flag
      linarith
    exact ⟨⟨_, b.held || c.held, b.fml, add_pos b.pos c.pos, total.trans d.le⟩, ok, rfl, rfl, one, rfl⟩
  exact ⟨((m, c), h, lk, r), ⟨hm, hc⟩, hh, hl, hr⟩

end SSA.AtomicVisibility.Accounting.Proofs
