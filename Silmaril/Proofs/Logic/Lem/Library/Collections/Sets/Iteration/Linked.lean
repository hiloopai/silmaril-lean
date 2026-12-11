module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Decoding the two original Set iterations and their stopping tests -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked.Proofs
open Core Recursion.Iteration.Sets
open scoped Shallow
noncomputable section
variable (isa : Bool) (δ : TyEnv 1) (dm : Bool) (f : Carrier isa δ → Carrier isa δ)

attribute [local irreducible] Recursion.Iteration.Sets.project value

theorem transform_view (x : Carrier isa δ) :
    transform isa δ f (view isa δ x) = view isa δ (f x) := by
  simp [transform, decoded, view]

/-- The observation hypotheses of the generic ordered recursion theorems. -/
theorem grows : (loop isa δ dm f).Grows (view isa δ) (transform isa δ f) := by
  constructor
  · intro x
    rw [transform_view]
    change (subset isa).apply δ dm (f x) x = true ↔ _
    rw [subset_eq]
    exact (carriers isa).subset_iff δ _ _
  · intro x _
    rw [transform_view]
    change (carriers isa).elts δ (.param 0) ((union isa).apply δ dm (f x) x) = _
    rw [union_eq, Carriers.union_eq]
    rfl

theorem bounded_eq (n : Nat) :
    decoded (carriers isa) δ ((value isa .bounded).apply δ dm n f) = bounded (transform isa δ f) n := by
  rw [bounded_value]
  apply (bounded_iff (carriers isa) (target isa) δ f (loop isa δ dm f).bounded).mp _ n
  refine ⟨rfl, fun i => ?_⟩
  funext x
  rw [Recursion.Iteration.Loop.bounded]
  change (if (show Bool from (subset isa).apply δ dm (f x) x) = true then x else
    (loop isa δ dm f).bounded i ((union isa).apply δ dm (f x) x)) = _
  rw [subset_eq, union_eq]
  rfl

theorem bounded_view (n : Nat) (x : Carrier isa δ) :
    view isa δ ((value isa .bounded).apply δ dm n f x) = bounded (transform isa δ f) n (view isa δ x) := by
  rw [← bounded_eq isa δ dm]; exact (transform_view _ _ _ x).symm

theorem trace (x y : Carrier isa δ) :
    (loop isa δ dm f).Trace x y ↔ view isa δ y ∈ unbounded (transform isa δ f) (view isa δ x) := by
  rw [trace_iff, returns, (grows isa δ dm f).test]
  simp only [← bounded_view isa δ dm f, exists_and_right]
  exact and_congr_left fun _ => exists_congr fun _ => (view isa δ).injective.eq_iff.symm

theorem termination (x : Carrier isa δ) :
    (loop isa δ dm f).Domain x ↔ (unbounded (transform isa δ f) (view isa δ x)).Dom := by
  rw [Recursion.Iteration.Loop.Domain, Part.dom_iff_mem]
  simp only [trace]
  exact (view isa δ).surjective.exists.symm

theorem unbounded_view (x : Carrier isa δ) :
    view isa δ ((value isa .unbounded).apply δ dm f x) =
      complete (transform isa δ f) (view isa δ (fallback isa δ)) (view isa δ x) := by
  unfold complete
  split
  · rename_i h
    obtain ⟨y, hy⟩ := (termination isa δ dm f x).mpr h
    rw [unbounded_trace hy]
    exact Part.mem_unique ((trace isa δ dm f x y).mp hy) (Part.get_mem h)
  · rename_i h
    rw [unbounded_outside (mt (termination isa δ dm f x).mp h)]

/-- In the actual profile the carrier point represents the empty set. -/
theorem fallback_view : view isa δ (fallback isa δ) = ∅ := by
  ext x
  change (carriers isa).pred δ (.param 0) (fallback isa δ) x = true ↔ False
  have eq : (carriers isa).pred δ (.param 0) (fallback isa δ) x = false := by
    cases isa <;> lem_rfl
  rw [eq]; simp

theorem on_return (x : Carrier isa δ) (y : Set (δ 0).carrier)
    (hy : y ∈ unbounded (transform isa δ f) (view isa δ x)) :
    (loop isa δ dm f).Domain x ∧ view isa δ ((value isa .unbounded).apply δ dm f x) = y := by
  obtain ⟨z,rfl⟩ := (view isa δ).surjective y
  have hz := (trace isa δ dm f x z).mpr hy
  exact ⟨⟨z,hz⟩, congrArg (view isa δ) (unbounded_trace hz)⟩

theorem finite (x : Carrier isa δ) (b : Set (δ 0).carrier) (fin : b.Finite)
    (inc : ∀ i, bounded (transform isa δ f) i (view isa δ x) \ view isa δ x ⊆ b) :
    (loop isa δ dm f).Domain x ∧
    (value isa .unbounded).apply δ dm f x = (value isa .bounded).apply δ dm b.ncard f x := by
  obtain ⟨dom, eq⟩ := on_return isa δ dm f x _ (finite_growth _ _ b fin inc)
  exact ⟨dom, (view isa δ).injective (eq.trans (bounded_view isa δ dm f _ _).symm)⟩

theorem least_result (mono : Monotone (transform isa δ f)) (x : Carrier isa δ)
    (dom : (loop isa δ dm f).Domain x) :
    view isa δ ((value isa .unbounded).apply δ dm f x) = least ⟨transform isa δ f, mono⟩ (view isa δ x) :=
  unbounded_lfp (F := ⟨transform isa δ f, mono⟩) (grows isa δ dm f) dom

/-- On the domain, the Isabelle seed result agrees exactly for a closed seed. -/
theorem agrees_seed (x : Carrier isa δ) (dom : (loop isa δ dm f).Domain x) :
    (value isa .unbounded).apply δ dm f x = x ↔ view isa δ (f x) ⊆ view isa δ x := by
  rw [returns_seed_iff dom, (grows isa δ dm f).test, transform_view]

/-- Off the domain, agreement with the seed can be accidental. -/
theorem seed_iff (x : Carrier isa δ) :
    (value isa .unbounded).apply δ dm f x = x ↔ view isa δ (f x) ⊆ view isa δ x ∨
      (¬ (loop isa δ dm f).Domain x ∧ view isa δ x = ∅) := by
  by_cases dom : (loop isa δ dm f).Domain x
  · simpa only [dom, not_true_eq_false, false_and, or_false] using agrees_seed isa δ dm f x dom
  · have hn : ¬ view isa δ (f x) ⊆ view isa δ x := by
      intro h
      have stop := ((grows isa δ dm f).test x).mpr ((transform_view isa δ f x).symm ▸ h)
      exact dom ⟨x, .done stop⟩
    erw [unbounded_outside dom, ← (view isa δ).injective.eq_iff, fallback_view]
    simp only [hn, dom, not_false_eq_true, true_and, false_or, eq_comm]

end
end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked.Proofs
