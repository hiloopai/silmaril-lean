module

public import Silmaril.SSA.HigherEEC.Obstructions
import Mathlib.Data.Finset.Range
import Silmaril.SSA.Krishnaswami.EEC.DualSem.Thms

public section

namespace Silmaril.Proofs.SSA.HigherEEC.Obstructions

open CategoryTheory MonoidalCategory
open _root_.SSA (ElgotModel)
open _root_.SSA.EEC (VTy ofTy)
open _root_.SSA.TypeModel
open Silmaril.SSA.HigherEEC Silmaril.SSA.HigherEEC.Obstructions
open scoped CategoryTheory.SemilatticeInf Silmaril.SSA.HigherEEC.Obstructions

-- An exponential of the bottom by {0} would be the largest set disjoint
-- from {0}. It cannot be the whole space or any finite subset.
theorem no_context_arrow :
    ¬ ∃ E : Sets, ∀ Γ : _root_.SSA.EEC.Ctx (sorts ℕ),
      Nonempty (setsInterp.ctx Γ ⟶ E) ↔
        Nonempty (setsInterp.ctx (.base 0 :: Γ) ⟶ setsInterp.vt .zero) := by
  rintro ⟨E, h⟩
  induction E using WithTop.recTopCoe with
  | top =>
    obtain ⟨f⟩ := (h []).mp ⟨𝟙 _⟩
    have bad : ⊤ ⊓ atom 0 ≤ ⊥ := leOfHom f
    simp [atom, ← WithTop.coe_bot] at bad
  | coe s =>
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
    have good : atom (n + 1) ⊓ atom 0 ≤ ⊥ := by
      simp [atom, ← WithTop.coe_inf, ← WithTop.coe_bot]
    have ctx : setsInterp.ctx [.base (n + 1)] = atom (n + 1) := top_inf_eq _
    have hx := h [.base (n + 1)]
    change Nonempty (setsInterp.ctx [.base (n + 1)] ⟶ (s : Sets)) ↔
      Nonempty (setsInterp.ctx [.base (n + 1)] ⊗ atom 0 ⟶ (⊥ : Sets)) at hx
    rw [ctx] at hx
    obtain ⟨f⟩ := hx.mpr ⟨homOfLE good⟩
    have mem : n + 1 ∈ s := Finset.singleton_subset_iff.mp (WithTop.coe_le_coe.mp (leOfHom f))
    exact Nat.not_succ_lt_self (Finset.mem_range.mp (hn mem))

theorem native_countable :
    (A : VTy oneSort.Base) → Countable ((interpretation (pointModel (Type)) ℕ).vt A)
  | .base _ => inferInstanceAs (Countable ℕ)
  | .unit => inferInstanceAs (Countable PUnit)
  | .zero => inferInstanceAs (Countable PEmpty)
  | .lolli _ _ => inferInstanceAs (Countable PUnit)
  | .prod a b => by
    have := native_countable a
    have := native_countable b
    change Countable ((interpretation (pointModel (Type)) ℕ).vt a ×
      (interpretation (pointModel (Type)) ℕ).vt b)
    infer_instance
  | .sum a b => by
    have := native_countable a
    have := native_countable b
    change Countable ((interpretation (pointModel (Type)) ℕ).vt a ⊕
      (interpretation (pointModel (Type)) ℕ).vt b)
    infer_instance

-- The source data types ignore the computation model.
theorem data_countable (N : ElgotModel (Type)) (A : oneSort.Ty) :
    Countable ((interpretation N ℕ).vt (ofTy A)) := by
  have h := native_countable (ofTy A)
  change Countable (_root_.SSA.EEC.vty _ (fun _ => ℕ) (ofTy A)) at h ⊢
  rw [_root_.SSA.EEC.vty_ofTy] at h ⊢
  exact h

theorem no_injection {D : Type} [Countable D] (f : (ℕ ⟶ ℕ) → D) : ¬ Function.Injective f := by
  intro hf
  have : Countable (ℕ ⟶ ℕ) := hf.countable
  have : Nonempty (ℕ ⟶ ℕ) := ⟨𝟙 ℕ⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ ⟶ ℕ)
  obtain ⟨n, hn⟩ := hg (↾fun k => g k k + 1)
  have bad : g n n = g n n + 1 := congrArg (fun i : ℕ ⟶ ℕ => i n) hn
  exact Nat.ne_of_lt (Nat.lt_succ_self _) bad

end Silmaril.Proofs.SSA.HigherEEC.Obstructions
