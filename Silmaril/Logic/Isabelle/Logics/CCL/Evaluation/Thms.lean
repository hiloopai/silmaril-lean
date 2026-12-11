module

public import Silmaril.Logic.Isabelle.Logics.CCL.Evaluation.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Evaluation.Fuel

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

theorem eval_sound {n t v} (h : eval? n t = some v) : Eval t v :=
  Proofs.Logic.Isabelle.Logics.CCL.Evaluation.sound h

theorem eval_complete {t v} (h : Eval t v) : ∃ N, ∀ n ≥ N, eval? n t = some v :=
  Proofs.Logic.Isabelle.Logics.CCL.Evaluation.complete h

theorem eval_fuel_iff (t : Term) (v : Value) : (∃ n, eval? n t = some v) ↔ Eval t v :=
  ⟨fun ⟨_, h⟩ => eval_sound h, fun h => let ⟨n, k⟩ := eval_complete h; ⟨n, k n le_rfl⟩⟩

theorem recursive_function (h : Body) : Eval (.recFun h) (.lam h (.recFun h)) :=
  .app (.lam _ _) (.lam _ _)

end Silmaril.Logic.Isabelle.Logics.CCL
