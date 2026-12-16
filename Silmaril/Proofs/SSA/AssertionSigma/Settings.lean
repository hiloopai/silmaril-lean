module

public import Silmaril.SSA.AssertionSigma.Settings.Defs

/-! # Exact observational orders for upper, nominal and semidecidable tests -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

open scoped Pointwise
open _root_.SSA.Nom

variable {X Y Atom : Type*} {r s : X → Set Y} {P : Set X}

/-- The observational hull is downward closure. -/
theorem mem_hull_upper [Preorder Y] {K : Set Y} {y : Y} :
    y ∈ hull (upper Y) K ↔ ∃ z ∈ K, y ≤ z :=
  ⟨fun k => k (Set.Ici y) (fun _ _ ab a => a.trans ab) le_rfl,
   fun ⟨z, hz, yz⟩ _ u a => ⟨z, hz, u yz a⟩⟩

theorem refines_upper [Preorder Y] :
    Refines (upper Y) P r s ↔ ∀ x ∈ P, ∀ y ∈ r x, ∃ z ∈ s x, y ≤ z := by
  simp only [refines_iff_hull, Set.subset_def, mem_hull_upper]

/-- Extension-closed tests still separate all deterministic partial outcomes. -/
theorem agrees_upper_graph [PartialOrder Y] {f g : X → Option Y} :
    Agrees (upper Y) P (graph f) (graph g) ↔ ∀ x ∈ P, f x = g x := by
  rw [agrees_iff, refines_upper, refines_upper]
  constructor
  · rintro ⟨a, b⟩ x p
    specialize a x p
    specialize b x p
    cases e : f x <;> cases e' : g x <;> simp [graph, e, e'] at *
    exact le_antisymm a b
  · intro h
    exact ⟨fun x p y e => ⟨y, (h x p).symm.trans e, le_rfl⟩,
      fun x p y e => ⟨y, (h x p).trans e, le_rfl⟩⟩

/-- A prefix that can extend the state and a region monotone in that
order suffice for the leak inequation. Allocation must actually be possible. -/
theorem extend_prefix [Preorder X] [Preorder Y] (k : X → Set X)
    (live : ∀ x ∈ P, ∃ z ∈ k x, x ≤ z) (locality : Observable (upper X) (upper Y) r) :
    Refines (upper Y) P r (seq k r) := by
  intro Q q x ⟨p, a⟩
  obtain ⟨z, kz, xz⟩ := live x p
  rw [may_seq]
  exact ⟨z, kz, locality Q q xz a⟩

/-- Even the *same* two truth values fail to yield partial-map
representation on an infinite poset with all upper tests. -/
theorem atInfinity_counterexample :
    PreservesUnions (upper ℕ) atInfinity ∧ PreservesInter (upper ℕ) atInfinity ∧
      ¬ ∃ f : Unit → Option ℕ, Represents (upper ℕ) atInfinity (graph f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _
    ext x
    exact ⟨fun ⟨n, U, u, a⟩ => ⟨_, ⟨U, u, rfl⟩, n, a⟩,
      fun ⟨_, ⟨U, u, rfl⟩, n, a⟩ => ⟨n, U, u, a⟩⟩
  · intro U u W w
    ext x
    exact ⟨fun ⟨n, a, b⟩ => ⟨⟨n, a⟩, n, b⟩, fun ⟨⟨n, a⟩, m, b⟩ =>
      ⟨max n m, u (le_max_left _ _) a, w (le_max_right _ _) b⟩⟩
  · rintro ⟨f, h⟩
    have above (n : ℕ) : ∃ m, f () = some m ∧ n ≤ m := by
      have e := h (Set.Ici n) (fun _ _ ab a => a.trans ab)
      have a : () ∈ atInfinity (Set.Ici n) := ⟨n, Nat.le_refl n⟩
      rw [e] at a
      exact a
    obtain ⟨n, e, _⟩ := above 0
    obtain ⟨m, d, hm⟩ := above (n+1)
    have := Option.some.inj (d.symm.trans e)
    omega

theorem supported_singleton [Nominal Atom Y] (y : Y) : {y} ∈ nominal Atom Y := by
  obtain ⟨S, h⟩ := Nominal.exists_supports (𝔸 := Atom) y
  exact ⟨S, fun π hp => by rw [Set.smul_set_singleton, h π hp]⟩

/-- Quantifying over arbitrary finite supports does not hide particular addresses. -/
theorem agrees_nominal [Nominal Atom Y] :
    Agrees (nominal Atom Y) P r s ↔ ∀ x ∈ P, r x = s x :=
  agrees_iff_eq_of_singletons supported_singleton

/-- With a *fixed* support, permutations fixing that support are invisible. -/
theorem supported_rename [MulAction (FinPerm Atom) Y] (S : Set Atom)
    (π : FinPerm Atom) (fixes : ∀ a ∈ S, π a = a) :
    Agrees (supported S) P r (fun x => π • r x) := by
  intro Q q
  have e : π • Q = Q := q π fixes
  ext x
  change x ∈ P ∧ (r x ∩ Q).Nonempty ↔ x ∈ P ∧ ((π • r x) ∩ Q).Nonempty
  conv_rhs => rw [← e, ← Set.smul_set_inter]
  simp

theorem enumerable_singleton [Primcodable Y] (y : Y) : {y} ∈ enumerable Y :=
  (Primrec.eq.comp Primrec.id (Primrec.const y)).computablePred.to_re

theorem agrees_enumerable [Primcodable Y] :
    Agrees (enumerable Y) P r s ↔ ∀ x ∈ P, r x = s x :=
  agrees_iff_eq_of_singletons enumerable_singleton

/-- Even the complement of one semidecidable test can fail semidecidability. -/
theorem enumerable_not_complemented :
    ∃ Q ∈ enumerable Nat.Partrec.Code, Qᶜ ∉ enumerable Nat.Partrec.Code :=
  ⟨{c | (c.eval 0).Dom}, ComputablePred.halting_problem_re 0, ComputablePred.halting_problem_not_re 0⟩

/-- External countability alone does not give an effective index for a family. -/
theorem enumerable_not_countably_closed :
    ∃ S ⊆ enumerable Nat.Partrec.Code, S.Countable ∧ ⋃₀ S ∉ enumerable Nat.Partrec.Code := by
  obtain ⟨Q, _, h⟩ := enumerable_not_complemented
  let S := (fun c => ({c} : Set Nat.Partrec.Code)) '' Qᶜ
  have e : ⋃₀ S = Qᶜ := by
    ext c
    simp [S]
  exact ⟨S, fun _ ⟨c, _, e⟩ => e ▸ enumerable_singleton c, (Set.to_countable _).image _, e.symm ▸ h⟩

/-- In §8's nominal poset, a fixed support permits both renaming unknown
names and extension of the renamed observation. -/
theorem mem_hull_supported_upper [Preorder Y] [MulAction (FinPerm Atom) Y]
    (mono : ∀ π : FinPerm Atom, Monotone (fun y : Y => π • y)) (S : Set Atom)
    {K : Set Y} {y : Y} :
    y ∈ hull (supported S ∩ upper Y) K ↔
      ∃ z ∈ K, ∃ π : FinPerm Atom, (∀ a ∈ S, π a = a) ∧ π • y ≤ z := by
  let U := {z | ∃ π : FinPerm Atom, (∀ a ∈ S, π a = a) ∧ π • y ≤ z}
  have stable (π : FinPerm Atom) (h : ∀ a ∈ S, π a = a) (z : Y) (hz : z ∈ U) :
      π • z ∈ U := by
    obtain ⟨τ, g, l⟩ := hz
    exact ⟨π * τ, fun a b => by rw [FinPerm.mul_apply, g a b, h a b],
      by rw [mul_smul]; exact mono π l⟩
  have su : U ∈ supported S := by
    intro π g
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun a => by simpa using stable π g _ a,
      fun a => stable π⁻¹ (fun i hi => FinPerm.inv_apply_of_fixes (g i hi)) _ a⟩
  have up : U ∈ upper Y := fun _ _ l ⟨π, g, h⟩ => ⟨π, g, h.trans l⟩
  constructor
  · intro h
    exact h U ⟨su, up⟩ ⟨1, fun _ _ => rfl, by simp⟩
  · rintro ⟨z, a, π, g, h⟩ V ⟨v, u⟩ b
    have e : π • y ∈ V := by rw [← v π g]; simpa
    exact ⟨z, a, u h e⟩

/-- If support varies freely, the nominal restriction adds no
identifications beyond the order, even for nondeterminism. -/
theorem hull_nominal_upper [Preorder Y] [Nominal Atom Y]
    (mono : ∀ π : FinPerm Atom, Monotone (fun y : Y => π • y)) (K : Set Y) :
    hull (nominal Atom Y ∩ upper Y) K = hull (upper Y) K := by
  ext y
  constructor
  · intro h
    obtain ⟨S, s⟩ := Nominal.exists_supports (𝔸 := Atom) y
    have k : y ∈ hull (supported (S : Set Atom) ∩ upper Y) K :=
      fun Q q => h Q ⟨⟨S, q.1⟩, q.2⟩
    obtain ⟨z, a, π, g, l⟩ := (mem_hull_supported_upper mono _).mp k
    exact mem_hull_upper.mpr ⟨z, a, (s π g) ▸ l⟩
  · exact fun h Q q => h Q q.2

end Silmaril.SSA.AssertionSigma.Proofs
