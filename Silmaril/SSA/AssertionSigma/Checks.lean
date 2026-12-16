module

import Silmaril.SSA.AssertionSigma.Thms
import Mathlib.CategoryTheory.Category.Preorder

/-! Examples and boundary cases for Neel Krishnaswami's *Answers in a dominance*. -/

namespace Silmaril.SSA.AssertionSigma

open CategoryTheory

/-- May success at one exit is compatible with an unsafe second exit. -/
example : () ∈ may (fun _ : Unit => Set.univ) {true} ∧
    () ∉ liberal (fun _ : Unit => Set.univ) {true} :=
  ⟨⟨true, trivial, rfl⟩, fun h => Bool.noConfusion (h (a := false) trivial)⟩

/-- The bare upper-test model can hide a smaller nondeterministic outcome. -/
example : Agrees (upper ℕ) Set.univ (fun _ : Unit => {0, 1}) (fun _ => {1}) := by
  rw [agrees_iff, refines_upper, refines_upper]
  simp

/-- The complement of an upward test can be unavailable. -/
example : (Set.Ici 1)ᶜ ∉ upper ℕ :=
  fun h => h (Nat.zero_le 1) (by simp) (Nat.le_refl 1)

/-- A truth available at stage zero, but absent at stage one. -/
private def earlier : Sieve (1 : ℕ) where
  arrows j _ := j = 0
  downward_closed a g := Nat.eq_zero_of_le_zero (a ▸ g.le)

/-- The pointwise complement would be true only at the later stage,
violating persistence under restriction in the ordinary topos of trees. -/
example : ¬ ∃ q : Sieve (1 : ℕ), ∀ {i : ℕ} (f : i ⟶ 1), q f ↔ ¬ earlier f := by
  rintro ⟨q, h⟩
  have a := q.downward_closed ((h (𝟙 1)).mpr Nat.one_ne_zero) (homOfLE (Nat.zero_le 1))
  exact (h _).mp a rfl

/-- In this non-Boolean presheaf example the full dominance supports §7. -/
example (A : Dominance.PSh ℕ) (b : ℕ → Transformer (Answer ((Dominance.all ℕ).tests A)) (Unit ⊕ ℕ))
    (k : Unit → Answer ((Dominance.all ℕ).tests A)) (v : ℕ → Answer ((Dominance.all ℕ).tests A))
    (h : unfold b k v ≤ v) : loop b k ≤ v :=
  loop_le b k v h

/-- User-facing induction on the extension-closed predicates of the concrete finite heap. -/
example (b : ℕ → Transformer (Answer (heapOpen (AssertionPowerset.Heap ℕ Bool))) (Unit ⊕ ℕ))
    (k : Unit → Answer (heapOpen (AssertionPowerset.Heap ℕ Bool))) :
    unfold b k (loop b k) = loop b k :=
  loop_fix b k

/-- The always-true test by itself suffices in the nonhalting reduction. -/
example : ¬ REPred (fun c => Agrees {Set.univ} {0} (search c) (fun _ => ∅)) :=
  agreement_not_re rfl

open Dominance

/-- On the ordinary tree of stages, the full dominance recovers even
stage-dependent exits of a transformer on internal continuations. -/
example {A B : PSh ℕ} (t : (all ℕ).power B ⟶ (all ℕ).power A)
    (hj : PreservesIndexedUnions t) (hm : PreservesBinaryMeets t) :
    ∃! g : A ⟶ (all ℕ).lifting.obj B, ((all ℕ).decode g).preimage = t :=
  (internal_representation (openDiagonal_all B) t).mp ⟨hj, hm⟩

private def bit (b : Bool) : one ℕ ⟶ (Functor.const ℕᵒᵖ).obj Bool where
  app _ := ↾fun _ => b
  naturality _ _ _ := rfl

/-- Removing observable equality can destroy uniqueness. -/
example : let p := (total ℕ).ofHom (bit true)
    let r := (total ℕ).ofHom (bit false)
    p ≠ r ∧ p.preimage = r.preimage := by
  refine ⟨fun h => ?_, (total_power_subsingleton _ _).elim _ _⟩
  have e := congrArg (fun f : (total ℕ).Map (one ℕ) _ => f.val 0 PUnit.unit) h
  exact Bool.noConfusion (Set.singleton_injective e)

end Silmaril.SSA.AssertionSigma
