module

public import Silmaril.Logic.Milawa.Level11.Waterfall.Defs
import Silmaril.Logic.Milawa.Level11.Split.Level7.Thms
import Silmaril.Logic.Milawa.Level11.Goals.Partitions.Thms
import Silmaril.Logic.Milawa.World.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Forced.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Thms
import Silmaril.Proofs.Logic.Milawa.Level11

public section

namespace Silmaril.Milawa.Level11.Waterfall.Proofs

open Level1 (Appeal)
open Rewrite.Conditional (Plan)

private theorem decode_split (options : Split.Options) :
    decodeSplitExtras (splitExtras options) = some options := by
  rcases options with ⟨lift, liftLimit, splitLimit⟩
  cases lift <;> rfl

private theorem runList_spec {ctx : Context} {worlds : List World} {index : Nat}
    {step : Clause → Option Waterstep}
    (sound : ∀ clause record, step clause = some record →
      record.clause = clause ∧ record.transitionOk ctx worlds index = true)
    (goals : Goals) {records : Forest} (made : runList step goals = some records) :
    records.roots = goals ∧ records.transitionOk ctx worlds index = true := by
  induction goals generalizing records with
  | nil =>
    have eq : Forest.nil = records := by simpa only [runList, Option.some.injEq] using made
    subst records
    exact ⟨rfl, rfl⟩
  | cons head tail ih =>
    cases h : step head with
    | none => simp [runList, h] at made
    | some first =>
      cases t : runList step tail with
      | none => simp [runList, h, t] at made
      | some rest =>
        simp [runList, h, t] at made
        subst records
        have ⟨headEq, headOk⟩ := sound head first h
        have ⟨tailEq, tailOk⟩ := ih t
        simp [Forest.roots, Forest.transitionOk, headEq, tailEq, headOk, tailOk]

private theorem scan_spec (control : Control) (lower : Object → Clause → Option Waterstep)
    (lowerOk : ∀ steps clause record, lower steps clause = some record →
      record.clause = clause ∧
        record.transitionOk control.ctx control.worlds control.selection.worldIndex = true)
    (strategy steps : Object) (clause : Clause) {record : Waterstep}
    (made : scan control lower strategy steps clause = some record) :
    record.clause = clause ∧ record.transitionOk control.ctx control.worlds control.selection.worldIndex = true := by
  induction steps generalizing clause record with
  | nat _ | symbol _ =>
    cases made
    exact ⟨rfl, rfl⟩
  | cons action rest _ ih =>
    cases kind : technique action with
    | skip => exact ih clause (by simpa only [scan, kind] using made)
    | urewrite =>
      cases resultEq : Rewrite.Unconditional.forward
          control.ctx control.worlds control.selection clause with
      | none => simp [scan, kind, resultEq] at made
      | some result =>
        by_cases unchanged : result.result = clause
        · apply ih clause
          simpa [scan, kind, resultEq, unchanged] using made
        · have row := Rewrite.Unconditional.forward_rowOk resultEq control.ufast
          cases childEq : lower rest result.result with
          | none => simp [scan, kind, resultEq, unchanged, childEq] at made
          | some child =>
            simp [scan, kind, resultEq, unchanged, childEq] at made
            subst record
            have ⟨root, valid⟩ := lowerOk rest _ _ childEq
            have projected : (⟨control.selection.theoryName, control.selection.worldIndex⟩ :
                Rewrite.Unconditional.Selection) = control.selection := by cases control.selection; rfl
            exact ⟨rfl, by simp [Waterstep.transitionOk, Forest.roots, Forest.transitionOk,
              Forest.nil, projected, root, unchanged, row, valid]⟩
    | conditionalRewrite restart =>
      cases planEq : Rewrite.Conditional.TacticPlan.make control.ctx control.worlds
          control.selection.worldIndex control.selection.theoryName control.cfast clause with
      | none => simp [scan, kind, planEq] at made
      | some output =>
        cases output with
        | failed _ =>
          apply ih clause
          simpa [scan, kind, planEq] using made
        | live plan =>
          have ⟨original, _, progress, checked⟩ := Rewrite.Conditional.TacticPlan.progressed_spec planEq
          let continuation := if restart then lower strategy else scan control lower strategy rest
          simp only [scan, kind, planEq, Option.bind_eq_bind, Option.bind_some] at made
          change ((runList continuation (Rewrite.Conditional.TacticPlan.children plan)).bind
            fun children => some (.crewrite plan children)) = some record at made
          have continuationOk : ∀ goal next, continuation goal = some next →
              next.clause = goal ∧
                next.transitionOk control.ctx control.worlds control.selection.worldIndex = true := by
            cases restart
            · exact fun goal _ h => ih goal h
            · exact lowerOk strategy
          cases childEq : runList continuation (Rewrite.Conditional.TacticPlan.children plan) with
          | none => simp [childEq] at made
          | some children =>
            simp [childEq] at made
            subst record
            obtain ⟨roots, valid⟩ := runList_spec continuationOk _ childEq
            have changed : plan.fields.prime.reverse ≠ plan.fields.original := original ▸ progress
            exact ⟨original, by simp [Waterstep.transitionOk, checked, changed, roots, valid]⟩
    | split lift =>
      let options : Split.Options := ⟨lift, control.world.liftlimit, control.world.splitlimit⟩
      let result := Split.Level7Adapter.construction options clause
      simp only [scan, kind] at made
      change (if result.progress then
        (runList (lower strategy) result.goals).bind
          fun children => some (.node "SPLIT" clause (splitExtras options) children)
        else scan control lower strategy rest clause) = some record at made
      by_cases progress : result.progress = true
      · cases childEq : runList (lower strategy) result.goals with
        | none => simp [progress, childEq] at made
        | some children =>
          simp [progress, childEq] at made
          subst record
          obtain ⟨roots, valid⟩ := runList_spec (lowerOk strategy) _ childEq
          have localProgress : (Split.Level7Adapter.construction options clause).progress = true := progress
          have localRoots : children.roots = (Split.Level7Adapter.construction options clause).goals := roots
          exact ⟨rfl, by simp [Waterstep.transitionOk, decode_split, localRoots, localProgress, valid]⟩
      · apply ih clause
        simpa [progress] using made

private theorem run_step_spec (control : Control) (strategy : Object) (depth : Nat) (steps : Object)
    (clause : Clause) {record : Waterstep} (made : run control strategy depth steps clause = some record) :
    record.clause = clause ∧ record.transitionOk control.ctx control.worlds control.selection.worldIndex = true := by
  induction depth generalizing steps clause record with
  | zero =>
    cases made
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    exact scan_spec control (run control strategy n) (fun steps clause _ h => ih steps clause h)
      strategy steps clause made

theorem run_spec (control : Control) (strategy : Object) (depth : Nat) (steps : Object)
    (goals : Goals) {records : Forest}
    (made : runForest control strategy depth steps goals = some records) :
    records.roots = goals ∧ records.transitionOk control.ctx control.worlds control.selection.worldIndex = true :=
  runList_spec (fun clause _ => run_step_spec control strategy depth steps clause) goals made

theorem source_spec {ctx : Context} {worlds : List World} {method : String} {extras : Extras}
    {old current : Goals} :
    sourceOk ctx worlds method extras old current = true ↔
      method = "WATERFALL" ∧ extras.records.shapeOk = true ∧ extras.records.roots = old ∧
      extras.records.frontier = current ∧ old ≠ current ∧
      ∃ world, World.resolve ctx extras.worldIndex worlds = some world ∧
        runForest (extras.control ctx worlds world) extras.strategy extras.maxDepth extras.strategy old = some extras.records := by
  cases world : World.resolve ctx extras.worldIndex worlds <;>
    simp [sourceOk, recompute, world, and_assoc]

private theorem clause_mem_claims {frontier : Goals} {clause : Clause}
    (present : clause ∈ frontier) {claims : List Formula}
    (ordered : goalFormulas frontier = some claims) :
    ∃ claim ∈ claims, clauseFormula clause = some claim := by
  induction frontier generalizing claims with
  | nil => cases present
  | cons head tail ih =>
    cases h : clauseFormula head with
    | none => simp [goalFormulas, List.mapM_cons, h] at ordered
    | some first =>
      cases t : goalFormulas tail with
      | none => simp [goalFormulas, List.mapM_cons, h,
          show List.mapM clauseFormula tail = none from t] at ordered
      | some rest =>
        simp [goalFormulas, List.mapM_cons, h,
          show List.mapM clauseFormula tail = some rest from t] at ordered
        subst claims
        rcases List.mem_cons.mp present with rfl | inTail
        · exact ⟨first, List.mem_cons_self, h⟩
        · obtain ⟨claim, member, formula⟩ := ih inTail t
          exact ⟨claim, List.mem_cons_of_mem _ member, formula⟩

private theorem stop_witness {ctx : Context} {worlds : List World} {index : Nat} {frontier : Goals} (pool : GoalVector ctx frontier)
    (tree : Waterstep) (tag : tree.method = "STOP") (valid : tree.transitionOk ctx worlds index = true)
    (present : tree.clause ∈ frontier) :
    ∃ (proof : Appeal) (output : GoalVector ctx [tree.clause]),
      output.proofs = [proof] ∧ StepRouting ctx worlds index pool.proofs tree proof := by
  obtain ⟨claim, member, formula⟩ := clause_mem_claims present (beq_iff_eq.mp pool.matchesGoals_eq)
  obtain ⟨proof, belongs, exactClaim⟩ := List.mem_map.mp member
  have found : (pool.proofs.find? (fun p => p.claim == claim)).isSome = true :=
    List.find?_isSome.mpr ⟨proof, belongs, beq_iff_eq.mpr exactClaim⟩
  obtain ⟨selected, first⟩ := Option.isSome_iff_exists.mp found
  have checked := Level11.Proofs.checkedForest_member pool.checked (List.mem_of_find?_eq_some first)
  have selectedClaim : (selected.claim == claim) = true :=
    List.find?_some (p := fun p : Appeal => p.claim == claim) first
  let appeal : CheckedAppeal ctx claim := ⟨selected, beq_iff_eq.mp selectedClaim, checked⟩
  let empty : GoalVector ctx [] := ⟨[], rfl, rfl⟩
  exact ⟨selected, empty.push formula appeal, rfl, .stop tag valid formula first⟩

private theorem cast_proofs {ctx : Context} {a b : Goals} (eq : a = b) (vector : GoalVector ctx a) :
    (eq ▸ vector : GoalVector ctx b).proofs = vector.proofs := by
  cases eq
  rfl

private theorem force_env_append {ctx : Context} {left right : List Formula}
    (env : left ++ right = [] ∨ Bridge.formulaEnvOk ctx = true) :
    (left = [] ∨ Bridge.formulaEnvOk ctx = true) ∧ (right = [] ∨ Bridge.formulaEnvOk ctx = true) := by
  rcases env with empty | ready
  · exact ⟨Or.inl (List.append_eq_nil_iff.mp empty).1,
      Or.inl (List.append_eq_nil_iff.mp empty).2⟩
  · exact ⟨Or.inr ready, Or.inr ready⟩

private theorem crewrite_child_witness {ctx : Context} {worlds : List World} {index : Nat}
    {plan : Level10.Live.Plan} (ready : Level10.Wrapper.SourceContext ctx)
    (guard : (Plan.live plan).sourceOk (Level9.Mixed.worldContext ctx worlds index) worlds index = true)
    (env : plan.fields.forced = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx (Rewrite.Conditional.TacticPlan.children plan)) :
    ∃ (parent : Appeal) (output : GoalVector ctx [plan.fields.original]),
      output.proofs = [parent] ∧ CrewriteRouting ctx worlds index plan input parent := by
  let parts := input.split (Plan.live plan).view.prime.toList (Rewrite.forcedClauses plan.fields.forced)
  obtain ⟨forces, lowered⟩ := Rewrite.lowerForcedList_complete parts.2 env
  let row : Rewrite.PlanInput ctx (Plan.live plan).view := ⟨parts.1, forces⟩
  obtain ⟨parent, output, goal, exactOutput, goalEq, built⟩ :=
    Rewrite.Conditional.live_row_witness ready guard row
  exact ⟨parent, output, exactOutput, forces, goal, lowered, goalEq, built⟩

mutual
  theorem route_step {ctx : Context} {worlds : List World} {index : Nat} {frontier : Goals}
      (ready : Level9.Wrapper.SourceContext ctx)
      (pool : GoalVector ctx frontier) (tree : Waterstep)
      (shape : tree.shapeOk = true) (arity : tree.arityOk ctx = true)
      (valid : tree.transitionOk ctx worlds index = true)
      (env : tree.forces = [] ∨ Bridge.formulaEnvOk ctx = true) (available : tree.frontier ⊆ frontier) :
      ∃ (proof : Appeal) (output : GoalVector ctx [tree.clause]),
        output.proofs = [proof] ∧ StepRouting ctx worlds index pool.proofs tree proof := by
    cases tree with
    | short method clause cdrAtom =>
      have tag : method = "STOP" := beq_iff_eq.mp valid
      subst method
      exact stop_witness pool (.short "STOP" clause cdrAtom) rfl valid (available List.mem_cons_self)
    | urewrite clause extras substeps =>
      have childShape : substeps.shapeOk = true := (Bool.and_eq_true_iff.mp shape).2
      have childArity : substeps.arityOk ctx = true := (Bool.and_eq_true_iff.mp arity).2
      have ⟨rowOk, childOk⟩ := Bool.and_eq_true_iff.mp valid
      generalize roots : substeps.roots = results at rowOk
      cases results with
      | nil => contradiction
      | cons result tail =>
        cases tail with
        | cons _ _ => contradiction
        | nil =>
          obtain ⟨_, checked⟩ := Bool.and_eq_true_iff.mp rowOk
          obtain ⟨children, routed⟩ :=
            route_forest ready pool substeps childShape childArity childOk env available
          let input : GoalVector ctx [result] := roots ▸ children
          obtain ⟨child, parent, output, childOnly, parentOnly, witness⟩ :=
            Rewrite.Unconditional.row_witness ready checked input
          have actual := (cast_proofs roots children).symm.trans childOnly
          exact ⟨parent, output, parentOnly, .urewrite roots (actual ▸ routed) witness⟩
    | crewrite plan substeps =>
      have childShape : substeps.shapeOk = true := (Bool.and_eq_true_iff.mp shape).2
      have childArity : substeps.arityOk ctx = true := (Bool.and_eq_true_iff.mp arity).2
      have ⟨rowOk, childOk⟩ := Bool.and_eq_true_iff.mp valid
      have ⟨checks, ordered⟩ := Bool.and_eq_true_iff.mp rowOk
      have checked := (Bool.and_eq_true_iff.mp checks).1
      have roots : substeps.roots = Rewrite.Conditional.TacticPlan.children plan := beq_iff_eq.mp ordered
      have ⟨formulaEnv, childEnv⟩ := force_env_append env
      obtain ⟨children, routed⟩ :=
        route_forest ready pool substeps childShape childArity childOk childEnv available
      let input : GoalVector ctx (Rewrite.Conditional.TacticPlan.children plan) := roots ▸ children
      obtain ⟨parent, output, singleton, witness⟩ := crewrite_child_witness ready checked formulaEnv input
      have actual := cast_proofs roots children
      exact ⟨parent, output, singleton, .crewrite input roots (actual.symm ▸ routed) witness⟩
    | node method clause extras substeps =>
      by_cases isStop : method = "STOP"
      · subst method
        exact stop_witness pool (.node "STOP" clause extras substeps) rfl valid
          (available List.mem_cons_self)
      by_cases isSplit : method = "SPLIT"
      · subst method
        have ⟨thisShape, childShape⟩ := Bool.and_eq_true_iff.mp shape
        have ⟨thisArity, childArity⟩ := Bool.and_eq_true_iff.mp arity
        have ⟨localOk, childOk⟩ := Bool.and_eq_true_iff.mp valid
        cases decoded : decodeSplitExtras extras with
        | none => simp [decoded] at localOk
        | some options =>
          simp only [decoded, Option.any_some, Bool.and_eq_true, beq_iff_eq] at localOk
          have oldOk : goalsOk ctx [clause] = true := by
            simp [goalsOk, thisArity, (Bool.and_eq_true_iff.mp thisShape).1]
          obtain ⟨children, routed⟩ :=
            route_forest ready pool substeps childShape childArity childOk env available
          let splitExtras : Split.FirstExtras := ⟨options, substeps.roots.length⟩
          have splitOk : Split.Level7Adapter.firstOk splitExtras [clause] substeps.roots = true := by
            simp [Split.Level7Adapter.firstOk, Split.firstSourceOk, splitExtras, localOk.1, localOk.2]
          obtain ⟨prior, c, tail, parent, roots, row, output⟩ :=
            Split.Level7Adapter.first_witness
              (Level8.Wrapper.SourceContext.toLevel7 ready).toLevel6 oldOk splitOk children
          obtain ⟨rfl, _⟩ := List.cons.inj roots
          have sized := children.proofs_length
          change prior.proofs = parent :: children.proofs.drop substeps.roots.length at output
          have parentOnly : prior.proofs = [parent] := by
            rw [← sized, List.drop_length] at output
            exact output
          change Split.Level7Adapter.RowWitness ctx options clause
            (children.proofs.take substeps.roots.length) parent at row
          rw [← sized, List.take_length] at row
          exact ⟨parent, prior, parentOnly, .split decoded routed row⟩
      · simp [Waterstep.transitionOk] at valid
  termination_by structural tree

  theorem route_forest {ctx : Context} {worlds : List World} {index : Nat} {frontier : Goals}
      (ready : Level9.Wrapper.SourceContext ctx)
      (pool : GoalVector ctx frontier) (trees : Forest)
      (shape : trees.shapeOk = true) (arity : trees.arityOk ctx = true)
      (valid : trees.transitionOk ctx worlds index = true)
      (env : trees.forces = [] ∨ Bridge.formulaEnvOk ctx = true) (available : trees.frontier ⊆ frontier) :
      ∃ output : GoalVector ctx trees.roots, ForestRouting ctx worlds index pool.proofs trees output.proofs := by
    cases trees with
    | endAt atom => exact ⟨⟨[], rfl, rfl⟩, .endAt atom⟩
    | cons head tail =>
      have ⟨headShape, tailShape⟩ := Bool.and_eq_true_iff.mp shape
      have ⟨headArity, tailArity⟩ := Bool.and_eq_true_iff.mp arity
      have ⟨headOk, tailOk⟩ := Bool.and_eq_true_iff.mp valid
      have ⟨headEnv, tailEnv⟩ := force_env_append env
      obtain ⟨proof, first, singleton, firstRoute⟩ := route_step ready pool head headShape
        headArity headOk headEnv (fun _ member => available (List.mem_append_left _ member))
      obtain ⟨rest, restRoute⟩ := route_forest ready pool tail tailShape tailArity tailOk tailEnv
        (fun _ member => available (List.mem_append_right _ member))
      refine ⟨first.append rest, ?_⟩
      change ForestRouting ctx worlds index pool.proofs (.cons head tail) (first.proofs ++ rest.proofs)
      rw [singleton]
      exact .cons firstRoute restRoute
  termination_by structural trees
end

theorem stop_lookup {ctx : Context} {worlds : List World} {index : Nat} {pool : List Appeal} {tree : Waterstep} {proof : Appeal}
    (routed : StepRouting ctx worlds index pool tree proof) (tag : tree.method = "STOP") :
    ∃ claim, clauseFormula tree.clause = some claim ∧
      pool.find? (fun p => p.claim == claim) = some proof := by
  cases routed with
  | stop _ _ formula first => exact ⟨_, formula, first⟩
  | split _ _ _ => exact False.elim ((by decide : ("SPLIT" : String) ≠ "STOP") tag)
  | urewrite _ _ _ => exact False.elim ((by decide : ("UREWRITE" : String) ≠ "STOP") tag)
  | crewrite _ _ _ _ => exact False.elim ((by decide : ("CREWRITE" : String) ≠ "STOP") tag)

theorem backward_witness {ctx : Context} {worlds : List World} {method : String}
    {extras : Extras} {old current : Goals}
    (accepted : sourceOk ctx worlds method extras old current = true)
    (arity : extras.records.arityOk ctx = true) (ready : Level9.Wrapper.SourceContext ctx)
    (env : extras.records.forces = [] ∨ Bridge.formulaEnvOk ctx = true)
    (pool : GoalVector ctx current) :
    ∃ output : GoalVector ctx old, ForestRouting ctx worlds extras.worldIndex pool.proofs extras.records output.proofs := by
  obtain ⟨_, shape, roots, frontier, _, world, _, recomputed⟩ := source_spec.mp accepted
  have valid := (run_spec (extras.control ctx worlds world) extras.strategy _ _ _ recomputed).2
  cases roots
  exact route_forest ready pool extras.records shape arity valid env
    (fun _ member => frontier ▸ member)

end Silmaril.Milawa.Level11.Waterfall.Proofs
