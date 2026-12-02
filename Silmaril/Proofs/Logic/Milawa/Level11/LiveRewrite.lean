module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Live.Defs
public import Silmaril.Logic.Milawa.Level11.Rewrite.Forced.Thms
public import Silmaril.Logic.Milawa.Level11.Rewrite.Thms

public section

namespace Silmaril.Milawa.Level11.Rewrite.Proofs

theorem liveTheory_checked {ctx : Context} {worlds : List World} {index : Nat}
    (live : LiveWorld ctx worlds index) (name : Object) :
    let theory := live.theory name
    theory.shapeOk = true ∧ theory.allRules (Rule.arityOk ctx) = true ∧
      theory.allRules (Rule.envOk ctx) = true := by
  cases name with
  | nat _ | cons _ _ => exact ⟨rfl, rfl, rfl⟩
  | symbol name =>
    dsimp [LiveWorld.theory, World.theory]
    cases h : live.world.theories.lookup name with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some theory =>
      obtain ⟨tableOk, found⟩ := World.resolve_iff.mp live.resolved
      obtain ⟨_, shape, arity, env⟩ := World.find_ok tableOk found
      obtain ⟨front, back, rows, _⟩ := List.lookup_eq_some_iff.mp h
      have mem : (name, theory) ∈ live.world.theories :=
        rows ▸ List.mem_append_right _ List.mem_cons_self
      simp only [World.shapeOk, World.arityOk, World.envOk, Bool.and_eq_true_iff] at shape arity env
      exact ⟨List.all_eq_true.mp shape.1.1.2 _ mem, List.all_eq_true.mp arity.1.1 _ mem,
        List.all_eq_true.mp env.1.1 _ mem⟩

theorem prepareGeneralCrewriteFirst_complete {ctx : Context} {plan : PlanView} {tail : Goals}
    (input : GoalVector ctx (plan.prime.toList ++ (tail ++ forcedClauses plan.forced)))
    (env : plan.forced = [] ∨ Bridge.formulaEnvOk ctx = true) :
    ∃ pieces, prepareGeneralCrewriteFirst plan tail input = some pieces ∧
      pieces.2.proofs = (input.proofs.drop plan.prime.toList.length).take tail.length := by
  let parts := partitionFirst plan.prime tail (forcedClauses plan.forced) input
  obtain ⟨forces, lowered⟩ := lowerForcedList_complete parts.forcedClauses env
  have ready : prepareCrewriteFirst .general plan tail (forcedClauses plan.forced) input =
      some (⟨parts.residual, forces⟩, parts.untouched) := by
    dsimp [parts] at lowered
    simp [prepareCrewriteFirst, parts, lowered]
  exact ⟨_, ready, prepareCrewriteFirst_untouched ready⟩

theorem prepareGeneralCrewriteAll_complete {ctx : Context} {plans : List PlanView}
    (input : GoalVector ctx (residuals plans ++ forcedClauses (forcedAll plans)))
    (env : forcedAll plans = [] ∨ Bridge.formulaEnvOk ctx = true) :
    ∃ pieces, prepareGeneralCrewriteAll plans input = some pieces := by
  let parts := input.split (residuals plans) (forcedClauses (forcedAll plans))
  obtain ⟨pool, lowered⟩ := lowerForcedList_complete parts.2 env
  obtain ⟨rows, routed⟩ := routePlans_complete pool plans parts.1
    (fun _ => Level10.keepLast_mem.mpr)
  dsimp [parts] at lowered routed
  exact ⟨⟨pool, rows⟩, by simp [prepareGeneralCrewriteAll, lowered, routed]⟩

end Silmaril.Milawa.Level11.Rewrite.Proofs
