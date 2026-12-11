module

public import Silmaril.Logic.Isabelle.Logics.CCL.Adequacy.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Adequacy.Termination

/-! # Adequacy of the object termination predicate -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

open Computational

theorem valid_dvg (M : Model) (t : Term) : sat M (seq (Dvg t)) ↔ Diverges t :=
  (valid_equal M t .bot).trans eq_bot_iff

theorem valid_trm (M : Model) (t : Term) : sat M (seq (Trm t)) ↔ Terminates t :=
  Proofs.Logic.Isabelle.Logics.CCL.Adequacy.valid_trm M t

/-- The derivation uses no evaluator steps, even as intermediate judgments. -/
theorem Eval.object_eq {t v} (h : Eval t v) : objectSystem.derives [] (seq (equal t v.term)) :=
  Proofs.Logic.Isabelle.Logics.CCL.Adequacy.result h

theorem object_trm_iff (t : Term) : Terminates t ↔ objectSystem.derives [] (seq (Trm t)) :=
  ⟨Proofs.Logic.Isabelle.Logics.CCL.Adequacy.trm,
    fun d => (valid_trm standard t).mp (sound standard (objectInclusion.derives d))⟩

theorem object_pure {j} (d : objectSystem.derives [] j) :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence j) :=
  (Ground.derives_empty_iff system code j).mp (objectInclusion.derives d)

theorem pure_sound (M : Model) {j}
    (d : (logic.{0} axioms).Derives Ground.signature ∅ (sentence j)) : sat M j :=
  sound M ((Ground.derives_empty_iff system code j).mpr d)

/-- Completeness for positive termination, without a completeness claim for divergence. -/
theorem trm_iff (t : Term) :
    Terminates t ↔ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (Trm t))) :=
  ⟨fun h => object_pure ((object_trm_iff t).mp h), fun d => (valid_trm standard t).mp (pure_sound standard d)⟩

/-- Operational order coincides with preservation of provable termination in every context. -/
theorem order_tests_iff (s t : Term) : Below s t ↔ ∀ b : Body, ∀ c,
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (Trm (b.call c s)))) →
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (Trm (b.call c t)))) := by
  simp only [← trm_iff]
  exact contextual_iff

theorem equality_tests_iff (s t : Term) : Equiv s t ↔ ∀ b : Body, ∀ c,
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (Trm (b.call c s)))) ↔
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (Trm (b.call c t)))) := by
  simp only [← trm_iff]
  exact contextual_eq_iff

end Silmaril.Logic.Isabelle.Logics.CCL
