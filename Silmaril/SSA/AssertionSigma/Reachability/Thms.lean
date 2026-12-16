module

public import Silmaril.SSA.AssertionSigma.Reachability.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Reachability

/-! # Finite exits and the open and closed loop rules -/

public section

namespace Silmaril.SSA.AssertionSigma

open OmegaCompletePartialOrder

universe u

variable {X Y H : Type u} {f : X → Set (Y ⊕ X)} {Q : Set Y} {I : Set X}

theorem may_unfold (f : X → Set (Y ⊕ X)) (Q : Set Y) :
    may (runs f) Q = may f (exits Q (may (runs f) Q)) :=
  Proofs.may_unfold f Q

theorem may_induct (h : may f (exits Q I) ⊆ I) : may (runs f) Q ⊆ I :=
  Proofs.may_induct h

/-- An invariant is sufficient for liberal partial correctness. -/
theorem liberal_invariant (h : I ⊆ liberal f (exits Q I)) : I ⊆ liberal (runs f) Q :=
  Proofs.liberal_invariant h

theorem liberal_unfold (f : X → Set (Y ⊕ X)) (Q : Set Y) :
    liberal (runs f) Q = liberal f (exits Q (liberal (runs f) Q)) :=
  Proofs.liberal_unfold f Q

/-- A well-founded decrease on one successful or continuing choice gives may termination. -/
theorem may_variant {lt : X → X → Prop} (wf : WellFounded lt)
    (h : ∀ x ∈ I, x ∈ may f (exits Q {z | z ∈ I ∧ lt z x})) :
    I ⊆ may (runs f) Q :=
  Proofs.may_variant wf h

variable {A : Tests H} [ChainClosed A]

theorem act_cont (r : H → Set (X × H)) (hr : Observable A (exitTests X A) r) :
    ωScottContinuous (act r hr) :=
  Proofs.act_cont r hr

/-- The continuous semantics records exactly the finite exits of the given relation. -/
theorem loop_reach (b : X → Transformer (Answer A) (Y ⊕ X)) (r : X → H → Set ((Y ⊕ X) × H))
    (rep : ∀ x k, (b x k).val = may (r x) (post k)) (k : Y → Answer A) :
    post (loop b k) = may (runs (transitions r)) (post k) :=
  Proofs.loop_reach b r rep k

/-- Bundle any region that maps admissible tests to admissible tests. -/
@[expose] def realize (r : H → Set (X × H)) (hr : Observable A (exitTests X A) r) :
    Transformer (Answer A) X :=
  ContinuousHom.ofFun (act r hr) (act_cont r hr)

theorem loop_realize (r : X → H → Set ((Y ⊕ X) × H))
    (hr : ∀ x, Observable A (exitTests (Y ⊕ X) A) (r x)) (k : Y → Answer A) :
    post (loop (fun x => realize (r x) (hr x)) k) = may (runs (transitions r)) (post k) :=
  loop_reach _ r (fun _ _ => rfl) k

/-- A loop of observable instructions has an observable precondition. -/
theorem observable_runs (r : X → H → Set ((Y ⊕ X) × H))
    (hr : ∀ x, Observable A (exitTests (Y ⊕ X) A) (r x)) :
    Observable (exitTests X A) (exitTests Y A) (runs (transitions r)) := by
  intro Q q x
  let k : Y → Answer A := fun y => ⟨_, q y⟩
  rw [show Q = post k from rfl, ← loop_realize r hr k]
  exact (loop (fun z => realize (r z) (hr z)) k x).property

end Silmaril.SSA.AssertionSigma
