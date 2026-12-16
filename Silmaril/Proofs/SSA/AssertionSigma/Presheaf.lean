module

public import Silmaril.SSA.AssertionSigma.Presheaf.Defs

/-! The external sets of observations are exactly open predicates. -/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance.Proofs

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B : PSh C}

theorem holds_injective : Function.Injective (holds (D := D) (A := A)) := by
  intro p q h
  ext i x y
  cases y
  exact Set.ext_iff.mp h ⟨i, x⟩

theorem holds_comp (p : D.Map A B) (q : D.Map B (one C)) :
    holds (p.comp q) = may (outcomes p) (holds q) := by
  ext ⟨i, x⟩
  exact ⟨fun ⟨y, a, b⟩ => ⟨⟨i, y⟩, ⟨y, a, rfl⟩, b⟩,
    fun ⟨_, ⟨y, a, rfl⟩, b⟩ => ⟨y, a, b⟩⟩

/-- Multiplication of two guards is again observable. -/
theorem inter_mem {P Q : Set (Points A)} (p : P ∈ D.tests A) (q : Q ∈ D.tests A) :
    P ∩ Q ∈ D.tests A := by
  obtain ⟨p, rfl⟩ := p
  obtain ⟨q, rfl⟩ := q
  let g : PartialGraph A (one C) :=
    { val := fun i x => p.val i x ∩ q.val i x
      single := fun h k => p.single h.1 k.1
      restrict := fun f _ _ h => ⟨p.restrict f h.1, q.restrict f h.2⟩ }
  refine ⟨⟨g, ?_⟩, rfl⟩
  intro i x
  have e : g.domain x = p.toPartialGraph.domain x ⊓ q.toPartialGraph.domain x := by
    ext j f
    exact ⟨fun ⟨y, a, b⟩ => ⟨⟨y, a⟩, y, b⟩, fun ⟨⟨y, a⟩, z, b⟩ => ⟨y, a, PUnit.ext z y ▸ b⟩⟩
  rw [e]
  exact D.local_inf _ _ (p.domain_open x) (fun _ f _ => D.stable f (q.domain_open x))

theorem chainClosed [HasIteration D] : ChainClosed (D.tests A) := by
  constructor
  · let g : PartialGraph A (one C) :=
      { val := fun _ _ => ∅
        single := fun h _ => h.elim
        restrict := fun _ _ _ h => h.elim }
    refine ⟨⟨g, ?_⟩, rfl⟩
    intro i x
    have e : g.domain x = ⊥ := by ext; simp [PartialGraph.domain, g]
    rw [e]
    exact HasIteration.empty _
  · intro c
    choose q h using fun n => (c n).property
    let g : PartialGraph A (one C) :=
      { val := fun i x => {y | ∃ n, y ∈ (q n).val i x}
        single := fun _ _ => PUnit.ext _ _
        restrict := fun f _ _ ⟨n, a⟩ => ⟨n, (q n).restrict f a⟩ }
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro i x
      let s := fun n => (q n).toPartialGraph.domain x
      have e : g.domain x = ⨆ n, s n := by
        ext j f
        simp only [iSup, Sieve.sSup_apply, Set.mem_range]
        exact ⟨fun ⟨y, n, a⟩ => ⟨s n, ⟨n, rfl⟩, y, a⟩, fun ⟨_, ⟨n, rfl⟩, y, a⟩ => ⟨y, n, a⟩⟩
      rw [e]
      apply HasIteration.chain s _ (fun n => (q n).domain_open x)
      rintro a b hab j f ⟨⟨⟩, v⟩
      have t : holds (q a) ⊆ holds (q b) := by rw [h, h]; exact c.monotone hab
      exact ⟨PUnit.unit, t (show ⟨j, A.map f.op x⟩ ∈ holds (q a) from v)⟩
    · ext ⟨i, x⟩
      simp only [Set.mem_iUnion, ← h]
      rfl

end Silmaril.SSA.AssertionSigma.Dominance.Proofs
