module

public import Silmaril.SSA.HeapSlice.Separation.Defs
public import Silmaril.SSA.HeapSlice.Images
public import Silmaril.SSA.HeapSlice.Parameters
import Silmaril.Proofs.SSA.HeapSlice.Separation

/-! # The laws of separating conjunction and the fibrewise obstruction (§2.6) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

namespace Split.Monoid

variable {A W : Type} [Nominal A W] {R : Split A W} (M : R.Monoid) (P Q S : Assertion A W)
include M

theorem star_comm : R.star P Q = R.star Q P := by
  apply Predicate.ext; intro w; simp only [R.star_iff]
  exact ⟨fun ⟨h, g, a, b, j⟩ => ⟨g, h, b, a, M.comm j⟩,
    fun ⟨h, g, a, b, j⟩ => ⟨g, h, b, a, M.comm j⟩⟩

theorem star_assoc : R.star (R.star P Q) S = R.star P (R.star Q S) :=
  Proofs.star_assoc M P Q S

theorem star_empty : R.star P M.empty = P := by
  apply Predicate.ext; intro w; rw [R.star_iff]
  exact ⟨fun ⟨h, _, p, rfl, j⟩ => R.unique (M.unit h) j ▸ p,
    fun p => ⟨w, M.emp, p, rfl, M.unit w⟩⟩

/-- At any non-unit footprint two inputs can agree locally while their
separating conjunctions differ. Thus no single fibrewise operation works. -/
theorem no_fiberwise_star (w : W) (hw : w ≠ M.emp) :
    ¬∃ op : product (omega A W) (omega A W) ⟶ omega A W, ∀ P Q : Assertion A W,
      lift _ _ (characteristic P) (characteristic Q) ≫ op = characteristic (R.star P Q) :=
  Proofs.no_fiberwise_star M w hw

end Split.Monoid

variable {A : Type} [DecidableEq A] (P Q : Assertion A (Heap A))

theorem heapStar_iff (w : Heap A) :
    (separation A (Heap A)).star P Q w ↔
      ∃ h g : Heap A, P h ∧ Q g ∧ Disjoint h.dom g.dom ∧ w = Heap.union h g :=
  (separation A (Heap A)).star_iff P Q w

/-- One inhabited location suffices for the obstruction. -/
theorem heap_no_fiberwise_star (a : A) :
    ¬∃ op : product (omega A (Heap A)) (omega A (Heap A)) ⟶ omega A (Heap A),
      ∀ P Q : Assertion A (Heap A), lift _ _ (characteristic P) (characteristic Q) ≫ op =
        characteristic ((separation A (Heap A)).star P Q) := by
  apply (laws A (Heap A)).no_fiberwise_star (Heap.single a (.num 0))
  intro e; have h : (Heap.single a (.num 0)).dom = ∅ := congrArg Heap.dom e
  simp at h

end Silmaril.SSA.HeapSlice
