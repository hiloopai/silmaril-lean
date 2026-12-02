module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Live.Defs
public import Silmaril.Logic.Milawa.Level11.Rewrite.Forced.Thms
public import Silmaril.Logic.Milawa.Level11.Rewrite.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.LiveRewrite

public section

namespace Silmaril.Milawa.Level11.Rewrite

theorem LiveWorld.tableOk {ctx : Context} {worlds : List World} {index : Nat}
    (live : LiveWorld ctx worlds index) : worldsOk ctx worlds = true :=
  (World.resolve_iff.mp live.resolved).1

theorem LiveWorld.found {ctx : Context} {worlds : List World} {index : Nat}
    (live : LiveWorld ctx worlds index) : World.find index worlds = some live.world :=
  (World.resolve_iff.mp live.resolved).2

theorem LiveWorld.checked {ctx : Context} {worlds : List World} {index : Nat}
    (live : LiveWorld ctx worlds index) :
    live.world.index = index ∧ live.world.shapeOk = true ∧
      live.world.arityOk ctx = true ∧ live.world.envOk ctx = true :=
  World.find_ok live.tableOk live.found

theorem LiveWorld.theory_checked {ctx : Context} {worlds : List World} {index : Nat}
    (live : LiveWorld ctx worlds index) (name : Object) :
    let theory := live.theory name
    theory.shapeOk = true ∧ theory.allRules (Rule.arityOk ctx) = true ∧
      theory.allRules (Rule.envOk ctx) = true :=
  Proofs.liveTheory_checked live name

theorem urewriteFirstProjection_iff {result : Clause} {old current : Goals} :
    urewriteFirstProjectionOk result old current = true ↔
      ∃ head tail, old = head :: tail ∧ result ≠ head ∧ current = result :: tail := by
  cases old <;> simp [urewriteFirstProjectionOk, and_assoc]

theorem urewriteAllProjection_iff {result old current : Goals} :
    urewriteAllProjectionOk result old current = true ↔
      old ≠ result ∧ old.length = result.length ∧ current = result := by
  simp [urewriteAllProjectionOk, and_assoc]

theorem crewriteFirstGeneralProjection_iff {plan : PlanView} {old current : Goals} :
    crewriteFirstProjectionOk .general plan old current = true ↔
      ∃ tail, plan.original :: tail = old ∧ plan.progress = true ∧
        plan.prime.toList ++ (tail ++ forcedClauses plan.forced) = current := by
  simpa [ForcedBridge.general] using crewriteFirstProjection_iff
    (bridge := .general) (plan := plan) (old := old) (current := current)

theorem crewriteAllGeneralProjection_iff {plans : List PlanView} {old current : Goals} :
    crewriteAllProjectionOk .general plans old current = true ↔
      old ≠ [] ∧ plans.any PlanView.progress = true ∧ plans.map PlanView.original = old ∧
        residuals plans ++ forcedClauses (forcedAll plans) = current := by
  simpa [ForcedBridge.general] using crewriteAllProjection_iff
    (bridge := .general) (plans := plans) (old := old) (current := current)

theorem prepareGeneralCrewriteFirst_complete {ctx : Context} {plan : PlanView} {tail : Goals}
    (input : GoalVector ctx (plan.prime.toList ++ (tail ++ forcedClauses plan.forced)))
    (env : plan.forced = [] ∨ Bridge.formulaEnvOk ctx = true) :
    ∃ pieces, prepareGeneralCrewriteFirst plan tail input = some pieces ∧
      pieces.2.proofs = (input.proofs.drop plan.prime.toList.length).take tail.length :=
  Proofs.prepareGeneralCrewriteFirst_complete input env

theorem prepareGeneralCrewriteAll_complete {ctx : Context} {plans : List PlanView}
    (input : GoalVector ctx (residuals plans ++ forcedClauses (forcedAll plans)))
    (env : forcedAll plans = [] ∨ Bridge.formulaEnvOk ctx = true) :
    ∃ pieces, prepareGeneralCrewriteAll plans input = some pieces :=
  Proofs.prepareGeneralCrewriteAll_complete input env

end Silmaril.Milawa.Level11.Rewrite
