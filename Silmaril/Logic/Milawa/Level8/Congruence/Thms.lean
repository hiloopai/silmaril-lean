module

public import Silmaril.Logic.Milawa.Level8.Congruence.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.Congruence

public section

namespace Silmaril.Milawa.Level8.Congruence

theorem Step.recognizes_iff (step : Step) : step.recognizes = true ↔ step.FieldsMatch :=
  Proofs.recognizes_iff step

theorem Step.sourceGuard_iff (step : Step) (ctx : Context) :
    step.sourceGuard ctx = true ↔
      step.FieldsMatch ∧ step.target.atbl ctx = true ∧ ∀ child ∈ step.children, child.atbl ctx = true :=
  Proofs.sourceGuard_iff step ctx

theorem Step.reductionGuard_iff (step : Step) (ctx : Context) :
    step.reductionGuard ctx = true ↔ step.sourceGuard ctx = true ∧ step.Requirements ctx :=
  Proofs.reductionGuard_iff step ctx

theorem Step.childrenGuard_iff (step : Step) (ctx : Context) (proofs : List Level1.Appeal) :
    step.childrenGuard ctx proofs = true ↔ step.OrderedChildren ctx proofs := by
  simp [Step.childrenGuard, Step.OrderedChildren, Bool.and_eq_true]

/-- Named applications use the registered arity. Applied lambdas use exactly
one ordered child per formal, including the zero-argument case. -/
theorem Step.source_arities {ctx : Context} {step : Step} (guard : step.sourceGuard ctx = true) :
    (∃ name, step.kind = .equivByArgs ∧ step.target.lhs = .call name step.leftArgs ∧
      step.target.rhs = .call name step.rightArgs ∧ ctx.hasArity name step.children.length = true) ∨
    (∃ formals body, step.kind = .lambdaEquivByArgs ∧
      step.target.lhs = .lambda formals body step.leftArgs ∧
      step.target.rhs = .lambda formals body step.rightArgs ∧ formals.length = step.children.length) :=
  Proofs.source_arities guard

/-- In either result mode, construct this step's exact Level 1 witness in the
supplied context from the checked, ordered equality children. -/
theorem Step.witness_accepted {ctx : Context} {step : Step} {proofs : List Level1.Appeal}
    (guard : step.reductionGuard ctx = true) (children : step.OrderedChildren ctx proofs) :
    ∃ appeal, step.witness proofs = some appeal ∧ Level1.level.Accepts ctx appeal step.target.formula :=
  Proofs.witness_accepted guard children

theorem Step.reduce_spec {ctx : Context} {step : Step} {proofs : List Level1.Appeal}
    {appeal : Level1.Appeal} :
    step.reduce ctx proofs = some appeal ↔
      step.reductionGuard ctx = true ∧ step.childrenGuard ctx proofs = true ∧
        step.witness proofs = some appeal := by
  cases guard : step.reductionGuard ctx <;> cases children : step.childrenGuard ctx proofs <;>
    simp [Step.reduce, guard, children]

theorem Step.reduce_accepted {ctx : Context} {step : Step} {proofs : List Level1.Appeal}
    (guard : step.reductionGuard ctx = true) (children : step.childrenGuard ctx proofs = true) :
    ∃ appeal, step.reduce ctx proofs = some appeal ∧ Level1.level.Accepts ctx appeal step.target.formula := by
  obtain ⟨appeal, built, accepted⟩ :=
    step.witness_accepted guard ((step.childrenGuard_iff ctx proofs).mp children)
  exact ⟨appeal, Step.reduce_spec.mpr ⟨guard, children, built⟩, accepted⟩

theorem Step.derives {ctx : Context} {step : Step} {proofs : List Level1.Appeal}
    (guard : step.reductionGuard ctx = true) (children : step.childrenGuard ctx proofs = true) :
    Level1.Derives ctx step.target.formula := by
  obtain ⟨_, _, accepted⟩ := step.reduce_accepted guard children
  exact Level1.level_contract accepted

end Silmaril.Milawa.Level8.Congruence
