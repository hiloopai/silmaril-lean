module

public import Silmaril.Logic.Isabelle.Logics.CCL.FirstOrder.Laws
import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.FirstOrder.Soundness

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

open Computational
variable (M : Model) {k} (η : Fin k → (firstOrder M).carrier)

theorem eval_quote (t : Term) : FOL.eval (firstOrder M) η (quote t) = obj t :=
  Proofs.Logic.Isabelle.Logics.CCL.Lower.eval_quote M η t

theorem eval_set (a : SetExp) : FOL.eval (firstOrder M) η (quoteSet a) = setBox (a.denote M) :=
  Proofs.Logic.Isabelle.Logics.CCL.Lower.eval_set M η a

theorem valid_seq (p : FOL.Formula 0) : sat M (seq p) ↔ FOL.holds (firstOrder M) Fin.elim0 p :=
  Proofs.Logic.Isabelle.Logics.CCL.Lower.valid_seq M p

theorem valid_eval (t : Term) (v : Value) : sat M (evaluation t v) ↔ Eval t v :=
  Proofs.Logic.Isabelle.Logics.CCL.Lower.valid_eval M t v

theorem valid_equal (s t : Term) : sat M (seq (equal s t)) ↔ Equiv s t :=
  (valid_seq M _).trans (Proofs.Logic.Isabelle.Logics.CCL.Lower.holds_equal M _ _ _)

theorem valid_po (s t : Term) : sat M (seq (po s t)) ↔ Below s t :=
  (valid_seq M _).trans (Proofs.Logic.Isabelle.Logics.CCL.Lower.holds_po M _ _ _)

theorem valid_member (t : Term) (a : SetExp) : sat M (seq (member t a)) ↔ cls t ∈ a.denote M :=
  (valid_seq M _).trans (Proofs.Logic.Isabelle.Logics.CCL.Lower.holds_member M _ _ _)

theorem valid_mono (f : MapExp) : sat M (seq (mono f)) ↔ Monotone (f.denote M) :=
  (valid_seq M _).trans (Proofs.Logic.Isabelle.Logics.CCL.Lower.holds_mono M _ _)

theorem valid_setEq (a b : SetExp) : sat M (seq (setEq a b)) ↔ a.denote M = b.denote M :=
  (valid_seq M _).trans (Proofs.Logic.Isabelle.Logics.CCL.Lower.holds_setEq M _ _ _)

theorem locallySound : system.LocallySound sat := Proofs.Logic.Isabelle.Logics.CCL.Lower.locallySound

theorem sound {j} (h : system.derives [] j) : sat M j :=
  Consequence.DerivationSystem.derives_soundFor locallySound _ _ h M (by simp [Consequence.listSat])

theorem Law.derives {p} (h : Law p) : system.derives [] (seq p) := fact (.law h)

/-- Exact adequacy for the closed evaluator, even with all object rules available. -/
theorem eval_derives_iff {t v} : Eval t v ↔ system.derives [] (evaluation t v) :=
  ⟨Proofs.Logic.Isabelle.Logics.CCL.Lower.eval_derives, fun h => (valid_eval _ _ _).mp (sound standard h)⟩

end Silmaril.Logic.Isabelle.Logics.CCL
