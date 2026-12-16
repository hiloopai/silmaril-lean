module

public import Silmaril.SSA.ConcurrentCompleteness.Holed.Defs
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Contexts
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Map
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Regions

/-! A common marker in Neel Krishnaswami's standard model. Neither the
signature nor the class of tests is extended by the proof. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom SepAlg Ref Pool
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Two exclusive cells at the same address have no separating product. -/
private def impossible (a : 𝔸) : Std.Fml 𝔸 := ⟨.star (.ptAny a) (.ptAny a), 0⟩

private theorem impossible_empty (a : 𝔸) : ¬ (impossible a).sem.Nonempty := by
  rintro ⟨p, _, _, ⟨x, rfl⟩, ⟨y, rfl⟩, hj⟩
  have hd : Disjoint ({a} : Finset 𝔸) {a} := (Heap.join_iff.mp hj.1).1
  exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self a) (Finset.mem_singleton_self a)

open Classical in
private noncomputable def restore (n : ℕ) (R : Std.Fml 𝔸) : Std.Fml 𝔸 :=
  if R.sem.Nonempty then R else ⟨.emp, n⟩

private theorem restore_smul (n : ℕ) (π : FinPerm 𝔸) (R : Std.Fml 𝔸) :
    restore n (π • R) = π • restore n R := by
  have keep : ∀ (ρ : FinPerm 𝔸) (P : Std.Fml 𝔸), P.sem.Nonempty → (ρ • P).sem.Nonempty :=
    fun ρ P ⟨p, hp⟩ => ⟨ρ • p, (Std.thr 𝔸).sem_smul ρ P p hp⟩
  have he : (π • R).sem.Nonempty ↔ R.sem.Nonempty :=
    ⟨fun h => by simpa only [inv_smul_smul] using keep π⁻¹ _ h, keep π R⟩
  unfold restore
  by_cases h : R.sem.Nonempty
  · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mp h)]
    rfl

private theorem restore_fixed (n : ℕ) (R : Std.Fml 𝔸) (h : R.sem.Nonempty) :
    restore n R = R := ite_eq_left h

private noncomputable def marker (a : 𝔸) :
    Fill 𝔸 (Std.model 𝔸).sig (Std.Fml 𝔸) (regHoles (Std.model 𝔸) [] (.arr (.base Std.SBase.lck))) :=
  fun _ _ => allocate (impossible a)

private theorem marker_supports (a : 𝔸) : Fill.Supports {a} (marker a) := by
  intro k π hπ γ
  have ha : π a = a := hπ a (Finset.mem_singleton_self a)
  have he : π • impossible a = impossible a := by
    change impossible (π a) = impossible a
    rw [ha]
  exact (Tree.smul_thrOp (S := (Std.model 𝔸).sig) π .newlock (impossible a)).trans
    (congrArg (allocate (S := (Std.model 𝔸).sig)) he)

private theorem restore_marker (n : ℕ) (a : 𝔸) :
    ∀ k γ, mapLocks (restore n) (marker a k γ) = regFill (region 𝔸 n) k γ := by
  intro k γ
  change mapLocks (restore n) (allocate (impossible a)) = (region 𝔸 n).den γ.1
  rw [map_allocate, restore, ite_eq_right (impossible_empty a), den_region]

variable (𝔸) in
theorem ctxEq (n m : ℕ) :
    Fill.CtxEq (Std.model 𝔸).Mt (Std.thr 𝔸).sem (regTy (label 𝔸 n m) (pre 𝔸)) ∅
      (regFill (region 𝔸 n)) (regFill (region 𝔸 m)) := by
  obtain ⟨a, _⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  exact ctxEq_of_marker Heap.w1 (Model.mt_persAct Std.localAct Heap.w1)
    (Model.mt_equivariant Std.equivariant) (Model.mt_noInvent Std.noInvent Heap.w1)
    (Std.thr 𝔸).sem_smul (restore_smul n) (restore_smul m) (restore_fixed n) (restore_fixed m)
    (valid 𝔸 (.inl rfl)).has (valid 𝔸 (.inr rfl)).has (marker_supports a)
    (restore_marker n a) (restore_marker m a)

end SSA.ConcurrentCompleteness.Proofs
