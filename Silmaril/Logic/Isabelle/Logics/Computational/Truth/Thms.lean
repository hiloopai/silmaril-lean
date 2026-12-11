module

public import Silmaril.Logic.Isabelle.Logics.Computational.Truth.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.Computational.Truth.Programs
import Silmaril.Proofs.Logic.Isabelle.Logics.Computational.Truth.Domains

/-! # Agreement of operational and domain interpretations on recursive truth expressions -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.Computational.Truth

open Semantics.Domain
universe u

variable {k : ℕ}

theorem flat_inj : Function.Injective flat := Proofs.Logic.Isabelle.Logics.Computational.Truth.flat_inj

theorem flat_order (v w : Option Bool) : flat v ≤ flat w ↔ v = none ∨ v = w := by
  rw [Flat.le_iff_eq_none_or_eq, ← show flat none = Part.none from rfl, flat_inj.eq_iff, flat_inj.eq_iff]

theorem env_surj (M : LCF.Model) : Function.Surjective (environment M (k := k)) :=
  Proofs.Logic.Isabelle.Logics.Computational.Truth.env_surj M

theorem operational (e : Truth k) (ρ : Env k) : CCL.Equiv (e.program ρ) (literal (e.value ρ)) :=
  Proofs.Logic.Isabelle.Logics.Computational.Truth.operational e ρ

theorem denotational (M : LCF.Model) (e : Truth k) (ρ : Env k) :
    LCF.denote M e.term (environment M ρ) = flat (e.value ρ) :=
  Proofs.Logic.Isabelle.Logics.Computational.Truth.denotational M e ρ

theorem bit_iff (e : Truth k) (ρ : Env k) (b : Bool) :
    CCL.Eval (e.program ρ) (.bit b) ↔ e.value ρ = some b :=
  Proofs.Logic.Isabelle.Logics.Computational.Truth.bit_iff (operational e ρ)

/-- The Boolean computed by the LCF interpretation is exactly a provable
CCL evaluation result, also when recursion is nested. -/
theorem result_iff (M : LCF.Model) (e : Truth k) (ρ : Env k) (b : Bool) :
    LCF.denote M e.term (environment M ρ) = Part.some b ↔
      (logic.{0} CCL.axioms).Derives Ground.signature ∅ (CCL.sentence (CCL.evaluation (e.program ρ) (.bit b))) := by
  erw [denotational, ← show flat (some b) = Part.some b from rfl, flat_inj.eq_iff]
  exact ((bit_iff e ρ b).symm.trans (CCL.eval_iff _ _))

theorem order_iff (M : LCF.Model) (s t : Truth k) (ρ : Env k) :
    CCL.Below (s.program ρ) (t.program ρ) ↔ LCF.holds M (.less s.term t.term) (environment M ρ) := by
  erw [LCF.holds, denotational, denotational, flat_order]
  exact Proofs.Logic.Isabelle.Logics.Computational.Truth.order (operational s ρ) (operational t ρ)

theorem equality_iff (M : LCF.Model) (s t : Truth k) (ρ : Env k) :
    CCL.Equiv (s.program ρ) (t.program ρ) ↔ LCF.holds M (.eq s.term t.term) (environment M ρ) := by
  rw [CCL.eq_iff, order_iff M, order_iff M]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem divergence_iff (M : LCF.Model) (e : Truth k) (ρ : Env k) :
    CCL.Diverges (e.program ρ) ↔ LCF.denote M e.term (environment M ρ) = ⊥ :=
  CCL.eq_bot_iff.symm.trans (equality_iff M e .bottom ρ)

/-- One open LCF judgment tests all environments. CCL represents each test
by a separate closed program. Both sides are in their unfolded institutions. -/
theorem order_sat_iff (M : LCF.Model) (N : CCL.Model) (s t : Truth k) :
    ((rooms.{u} LCF.axioms).obj Ground.signature).Sat (LCF.expand M)
      (LCF.sentence (LCF.judgment (.less s.term t.term))) ↔
    ∀ ρ, ((rooms.{u} CCL.axioms).obj Ground.signature).Sat (CCL.expand N)
      (CCL.sentence (seq (CCL.po (s.program ρ) (t.program ρ)))) := by
  simp only [LCF.holds_iff, CCL.order_iff, order_iff M]
  exact (env_surj M).forall

theorem equality_sat_iff (M : LCF.Model) (N : CCL.Model) (s t : Truth k) :
    ((rooms.{u} LCF.axioms).obj Ground.signature).Sat (LCF.expand M)
      (LCF.sentence (LCF.judgment (.eq s.term t.term))) ↔
    ∀ ρ, ((rooms.{u} CCL.axioms).obj Ground.signature).Sat (CCL.expand N)
      (CCL.sentence (seq (CCL.equal (s.program ρ) (t.program ρ)))) := by
  simp only [LCF.holds_iff, CCL.equality_iff, equality_iff M]
  exact (env_surj M).forall

end Silmaril.Logic.Isabelle.Logics.Computational.Truth
