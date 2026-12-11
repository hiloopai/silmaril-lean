module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Sets.Iteration.Laws

/-! # Least closed extensions and termination of Set iteration -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration

open Semantics.Domain
variable {α : Type} (f : Set α → Set α) (s : Set α) (n : Nat) (F : Set α →o Set α)

theorem step_eq : step f s = s ↔ f s ⊆ s :=
  Proofs.step_eq f s

theorem zero : bounded f 0 s = s :=
  Proofs.zero f s

theorem succ : bounded f (n+1) s = step f (bounded f n s) :=
  Proofs.succ f s n

theorem closed (h : f s ⊆ s) : bounded f n s = s :=
  Proofs.closed f s n h

open Classical in
theorem rows :
    bounded f (n+1) s = if f s ⊆ s then s else bounded f n (f s ∪ s) :=
  Proofs.rows f s n

open Classical in
theorem unique (g : Nat → Set α → Set α) (z : ∀ x, g 0 x = x)
    (r : ∀ i x, g (i+1) x = if f x ⊆ x then x else g i (f x ∪ x)) :
    g = bounded f :=
  Proofs.unique f g z r

theorem increasing : Monotone (fun i => bounded f i s) :=
  Proofs.increasing f s

theorem contains : s ⊆ bounded f n s :=
  Proofs.contains f s n

theorem stable : bounded f (n+1) s = bounded f n s ↔ f (bounded f n s) ⊆ bounded f n s :=
  Proofs.stable f s n

/-- No monotonicity in the transformer is needed for the partial solution. -/
theorem graph :
    Parameterized.results (unbounded f) =
      Parameterized.lfp Parameterized.Iteration.relBody (Parameterized.results (next f)) := by
  rw [unbounded, ← Parameterized.Iteration.fix_partBody_eq_iter, Parameterized.Iteration.results_fix_partBody]

theorem returns (y : Set α) :
    y ∈ unbounded f s ↔ (∃ i, bounded f i s = y) ∧ f y ⊆ y :=
  Proofs.returns f s y

theorem domain :
    (unbounded f s).Dom ↔ ∃ i, bounded f (i+1) s = bounded f i s := by
  simp only [Part.dom_iff_mem, returns, stable]
  aesop

theorem diverges :
    unbounded f s = Part.none ↔ ∀ i, bounded f i s ⊂ bounded f (i+1) s := by
  rw [Part.eq_none_iff, ← not_exists, ← Part.dom_iff_mem, domain]
  simp [Set.ssubset_iff_subset_ne, increasing f s (Nat.le_succ _), eq_comm]

open Classical in
theorem agrees (g : Set α → Set α)
    (r : ∀ x, g x = if f x ⊆ x then x else g (f x ∪ x)) {y : Set α} (h : y ∈ unbounded f s) :
    g s = y :=
  Proofs.agrees f s g r h

theorem unfold_least : F (least F s) ∪ s = least F s :=
  Proofs.unfold_least s F

theorem least_isLeast : IsLeast {x | s ⊆ x ∧ F x ⊆ x} (least F s) :=
  Proofs.least_isLeast s F

theorem fixed_iff : F (least F s) = least F s ↔ s ⊆ F (least F s) :=
  ⟨fun e => e.symm ▸ (least_isLeast s F).1.1,
   fun h => (Set.union_eq_left.mpr h).symm.trans (unfold_least s F)⟩

theorem least_empty : least F ∅ = F.lfp :=
  le_antisymm ((least_isLeast ∅ F).2 ⟨Set.empty_subset _, F.map_lfp.le⟩)
    (F.lfp_le (least_isLeast ∅ F).1.2)

theorem bounded_le : bounded F n s ⊆ least F s :=
  Proofs.bounded_le s n F

theorem exact_iff :
    bounded F n s = least F s ↔ F (bounded F n s) ⊆ bounded F n s :=
  Proofs.exact_iff s n F

theorem returns_least (y : Set α) :
    y ∈ unbounded F s ↔ (∃ i, bounded F i s = least F s) ∧ y = least F s :=
  Proofs.returns_least s F y

/-- A finite bound on new elements suffices even if the seed is infinite.
No monotonicity of the function is required. -/
theorem finite_growth (b : Set α) (fin : b.Finite)
    (inc : ∀ i, bounded f i s \ s ⊆ b) :
    bounded f b.ncard s ∈ unbounded f s :=
  Proofs.finite_growth f s b fin inc

/-- The only continuity requirement here is at the union of this chain. -/
theorem union_eq_iff :
    (⋃ i, bounded F i s) = least F s ↔
    F (⋃ i, bounded F i s) ⊆ ⋃ i, bounded F i s :=
  ⟨fun e => by rw [e]; exact (least_isLeast s F).1.2, fun h =>
    le_antisymm (Set.iUnion_subset fun i => bounded_le s i F)
      ((least_isLeast s F).2 ⟨Set.subset_iUnion (bounded F · s) 0, h⟩)⟩

theorem union_eq
    (hc : F (⋃ i, bounded F i s) ⊆ ⋃ i, F (bounded F i s)) :
    (⋃ i, bounded F i s) = least F s := by
  refine (union_eq_iff s F).mpr (hc.trans (Set.iUnion_subset fun i => ?_))
  apply Set.Subset.trans _ (Set.subset_iUnion (bounded F · s) (i+1))
  rw [succ]; exact Set.subset_union_left

theorem finite_least (fin : (least F s \ s).Finite) :
    bounded F (least F s \ s).ncard s = least F s :=
  ((returns_least s F _).mp (finite_growth F s _ fin
    (fun i _ h => ⟨bounded_le s i F h.1, h.2⟩))).2

open Classical in
theorem partial_rows :
    unbounded f s = if f s ⊆ s then Part.some s else unbounded f (step f s) :=
  Proofs.partial_rows f s

open Classical in
theorem complete_rows (d : Set α) :
    complete f d s = if f s ⊆ s then s else complete f d (f s ∪ s) :=
  Proofs.complete_rows f s d

open Classical in
theorem arbitrary (d : Set α) (h : ¬ (unbounded f s).Dom) :
    ∃ g : Set α → Set α, (∀ x, g x = if f x ⊆ x then x else g (f x ∪ x)) ∧ g s = d :=
  ⟨complete f d, fun x => complete_rows f x d, by simp [complete, h]⟩

end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration
