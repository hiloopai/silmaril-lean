module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Mathematical.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets.Proofs
open Core Library.Collections.Sets.Iteration
attribute [local irreducible] project value subset union
variable (isa : Bool) (δ : TyEnv 1) (dm : Bool) (f : Carrier isa δ → Carrier isa δ)
variable (x y : Carrier isa δ)

theorem transform_apply :
    transform isa δ f (elements isa δ x) = elements isa δ (f x) :=
  congrArg (fun v => elements isa δ (f v)) ((elements isa δ).symm_apply_apply x)

theorem stop_iff :
    (loop isa δ dm f).stop x = true ↔ transform isa δ f (elements isa δ x) ⊆ elements isa δ x := by
  change (subset isa).apply δ dm (f x) x = true ↔ _
  rw [subset_value, transform_apply]
  exact (carriers isa).subset_iff δ (f x) x

theorem update_eq :
    elements isa δ ((loop isa δ dm f).next x) = transform isa δ f (elements isa δ x) ∪ elements isa δ x := by
  change elements isa δ ((union isa).apply δ dm (f x) x) = _
  rw [union_value, transform_apply]
  exact (carriers isa).union_eq (target isa) none δ (f x) x

theorem bounded_eq (n : Nat) :
    elements isa δ ((value isa .bounded).apply δ dm n f x) =
      bounded (transform isa δ f) n (elements isa δ x) := by
  let L := loop isa δ dm f
  have h := (bounded_iff (carriers isa) (target isa) δ f L.bounded).mp
  have eq := h ⟨rfl, fun j => by
    funext s
    change (if L.stop s then s else L.bounded j (L.next s)) = _
    have u : L.stop s = (carriers isa).subset δ (f s) s :=
      congrFun (congrFun (subset_value isa δ dm) (f s)) s
    have v : L.next s = ((carriers isa).executable (target isa) none .union).get rfl δ (f s) s :=
      congrFun (congrFun (union_value isa δ dm) (f s)) s
    rw [u, v]
    rfl⟩
  rw [bounded_value]
  exact (transform_apply isa δ (L.bounded n) x).symm.trans (congrFun (eq n) (elements isa δ x))

theorem trace_eq :
    (loop isa δ dm f).Trace x y ↔ elements isa δ y ∈ unbounded (transform isa δ f) (elements isa δ x) := by
  rw [Sets.trace_iff, returns, stop_iff]
  rw [exists_and_right]
  apply and_congr_left'
  apply exists_congr
  intro n
  rw [← bounded_eq isa δ dm f x]
  exact (elements isa δ).injective.eq_iff.symm

theorem domain_eq :
    (loop isa δ dm f).Domain x ↔ (unbounded (transform isa δ f) (elements isa δ x)).Dom := by
  rw [Loop.Domain, Part.dom_iff_mem]
  simp only [trace_eq]
  exact (elements isa δ).surjective.exists.symm

theorem unbounded_eq :
    elements isa δ ((value isa .unbounded).apply δ dm f x) =
      complete (transform isa δ f) ∅ (elements isa δ x) := by
  classical
  unfold complete
  split
  · rename_i dom
    obtain ⟨y, p⟩ := (domain_eq isa δ dm f x).mpr dom
    rw [unbounded_trace p]
    exact Part.mem_unique ((trace_eq isa δ dm f x y).mp p) (Part.get_mem dom)
  · rename_i neg
    rw [unbounded_outside (mt (domain_eq isa δ dm f x).mp neg), fallback_eq]
    exact (carriers isa).empty_eq (target isa) none δ

theorem expected_eq (k : Kind) : expected isa δ k = mathematical isa δ k := by
  rw [← value_eq]
  cases k with
  | bounded =>
    funext d n g s
    exact (elements isa δ).eq_symm_apply.mpr (bounded_eq isa δ d g s n)
  | unbounded =>
    funext d g s
    exact (elements isa δ).eq_symm_apply.mpr (unbounded_eq isa δ d g s)

end Silmaril.Logic.Lem.Recursion.Iteration.Sets.Proofs
