module

public import Silmaril.Calculi.ForspImplementations.Elgot.Kleisli
public import Silmaril.Calculi.ForspImplementations.Elgot.Relational
public import Silmaril.Calculi.ForspImplementations.Examples
import Silmaril.Calculi.ForspElgot.Relational.Thms

/-! # Unbounded meaning under a change of implementation -/

public section
namespace Silmaril.Calculi.Forsp.Implementation.Examples

open ForspElgot Elgot
open Map.Examples (embed)

universe u

variable (m : Type → Type u) [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- Use the composed language extension and change from lists to arrays.
The portable source result includes the value and residual store. -/
theorem compile_expression (b : source.model.types.Value) (st : source.model.types.Store) :
    target.machine.types.viewValue <$>
      (target.machine.elgot m).eval (embed.obj b) (embed.store st).load =
        embed.valueObservation <$> (source.portableElgot m).eval b st := by
  rw [← (target.projects (m := m)).expression, Store.view_load]
  exact compile.respects.elgot_expression (LawfulImplementation.elgot_commutes compile) b st

/-- The old reserved spelling occurs twice, once in code and once as data.
The extracted value is the tag and the incoming stack survives unchanged. -/
theorem quoted_tag (st : source.model.types.Store) :
    target.machine.types.viewValue <$>
      (target.machine.elgot m).eval
        (embed.obj (.pair (.sym (source.portableElgot m).rules.quote) (.pair (.sym "quote") .nil)))
        (embed.store st).load = pure (.ok (.sym none), embed.store st) := by
  rw [compile_expression]
  simp [Interpretation.eval, Interpretation.expression, denoteValue, StateT.run, code_quote, valueResult]
  rfl

/-- Every choice becomes a possible terminal store. -/
theorem choice_returns {X : Type} (x : X) :
    .ok ⟨[], [.data x], ()⟩ ∈ ((choice X).elgot.config (request X)).run :=
  (mem_denoteConfig _ _ _ _).mpr
    ⟨3, .step (can_pick x) (.step (.passive rfl) (.done .done))⟩

/-- Forgetting the bit gives exactly the direct image, including both
Boolean branches even though they now yield a single outcome. -/
theorem forgetBit_config :
    ((choice Unit).elgot.config (request Unit)).run =
      forgetBit.map.outcome '' ((choice Bool).elgot.config (request Bool)).run :=
  Model.Hom.elgot_config forgetBit (request Bool)

end Silmaril.Calculi.Forsp.Implementation.Examples
