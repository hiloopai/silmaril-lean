module

public import Silmaril.Logic.Milawa.Level11.Waterfall.Defs
import Silmaril.Logic.Milawa.Level11.Split.Level7.Thms
import Silmaril.Logic.Milawa.Level11.Goals.Partitions.Thms
import Silmaril.Logic.Milawa.World.Thms
import Silmaril.Proofs.Logic.Milawa.Level11

public section

namespace Silmaril.Milawa.Level11.Waterfall.Proofs

open Level1 (Appeal)

private theorem decode_split (options : Split.Options) :
    decodeSplitExtras (splitExtras options) = some options := by
  rcases options with ⟨lift, liftLimit, splitLimit⟩
  cases lift <;> rfl

private theorem select_spec (world : World) (clause : Clause) (steps : Object)
    {options : Split.Options} {goals : Goals}
    (chosen : select world clause steps = .split options goals) :
    (Split.Level7Adapter.construction options clause).progress = true ∧
      (Split.Level7Adapter.construction options clause).goals = goals := by
  induction steps with
  | symbol _ | nat _ => cases chosen
  | cons action rest actionIH restIH =>
    simp only [select] at chosen
    cases h : technique action with
    | rewrite => simp [h] at chosen
    | skip => exact restIH (by simpa only [h] using chosen)
    | split lift =>
      simp only [h] at chosen
      split at chosen
      next progress =>
        cases chosen
        exact ⟨progress, rfl⟩
      next => exact restIH chosen

private theorem runList_spec {step : Clause → Option Waterstep}
    (sound : ∀ clause record, step clause = some record →
      record.clause = clause ∧ record.transitionOk = true) (goals : Goals) {records : Forest}
    (made : runList step goals = some records) : records.roots = goals ∧ records.transitionOk = true := by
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

private theorem run_step_spec (world : World) (strategy : Object) (depth : Nat) (steps : Object)
    (clause : Clause) {record : Waterstep} (made : run world strategy depth steps clause = some record) :
    record.clause = clause ∧ record.transitionOk = true := by
  induction depth generalizing steps clause record with
  | zero =>
    have eq : stop clause = record := Option.some.inj made
    subst record
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [run] at made
    cases h : select world clause steps with
    | exhausted =>
      simp [h] at made
      subst record
      exact ⟨rfl, rfl⟩
    | unsupported => simp [h] at made
    | split options goals =>
      have ⟨progress, exactGoals⟩ := select_spec world clause steps h
      cases hs : runList (run world strategy n strategy) goals with
      | none => simp [h, hs] at made
      | some children =>
        simp [h, hs] at made
        subst record
        have ⟨roots, valid⟩ := runList_spec (fun _ _ h => ih strategy _ h) goals hs
        exact ⟨rfl, by simp [Waterstep.transitionOk, decode_split, progress, roots, exactGoals, valid]⟩

theorem run_spec (world : World) (strategy : Object) (depth : Nat) (steps : Object)
    (goals : Goals) {records : Forest}
    (made : runForest world strategy depth steps goals = some records) :
    records.roots = goals ∧ records.transitionOk = true :=
  runList_spec (fun clause _ => run_step_spec world strategy depth steps clause) goals made

theorem source_spec {ctx : Context} {worlds : List World} {method : String} {extras : Extras}
    {old current : Goals} :
    sourceOk ctx worlds method extras old current = true ↔
      method = "WATERFALL" ∧ extras.records.shapeOk = true ∧ extras.records.roots = old ∧
      extras.records.frontier = current ∧ old ≠ current ∧
      ∃ world, World.resolve ctx extras.worldIndex worlds = some world ∧
        runForest world extras.strategy extras.maxDepth extras.strategy old = some extras.records := by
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

private theorem stop_witness {ctx : Context} {frontier : Goals} (pool : GoalVector ctx frontier)
    (tree : Waterstep) (tag : tree.method = "STOP") (valid : tree.transitionOk = true)
    (present : tree.clause ∈ frontier) :
    ∃ (proof : Appeal) (output : GoalVector ctx [tree.clause]),
      output.proofs = [proof] ∧ StepRouting ctx pool.proofs tree proof := by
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

mutual
  theorem route_step {ctx : Context} {frontier : Goals} (ready : Level6.SourceContext ctx)
      (pool : GoalVector ctx frontier) (tree : Waterstep)
      (shape : tree.shapeOk = true) (arity : tree.arityOk ctx = true)
      (valid : tree.transitionOk = true) (available : tree.frontier ⊆ frontier) :
      ∃ (proof : Appeal) (output : GoalVector ctx [tree.clause]),
        output.proofs = [proof] ∧ StepRouting ctx pool.proofs tree proof := by
    cases tree with
    | short method clause cdrAtom =>
      have tag : method = "STOP" := beq_iff_eq.mp valid
      subst method
      exact stop_witness pool (.short "STOP" clause cdrAtom) rfl valid (available List.mem_cons_self)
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
            route_forest ready pool substeps childShape childArity childOk available
          let splitExtras : Split.FirstExtras := ⟨options, substeps.roots.length⟩
          have splitOk : Split.Level7Adapter.firstOk splitExtras [clause] substeps.roots = true := by
            simp [Split.Level7Adapter.firstOk, Split.firstSourceOk, splitExtras, localOk.1, localOk.2]
          obtain ⟨prior, c, tail, parent, roots, row, output⟩ :=
            Split.Level7Adapter.first_witness ready oldOk splitOk children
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

  theorem route_forest {ctx : Context} {frontier : Goals} (ready : Level6.SourceContext ctx)
      (pool : GoalVector ctx frontier) (trees : Forest)
      (shape : trees.shapeOk = true) (arity : trees.arityOk ctx = true)
      (valid : trees.transitionOk = true) (available : trees.frontier ⊆ frontier) :
      ∃ output : GoalVector ctx trees.roots, ForestRouting ctx pool.proofs trees output.proofs := by
    cases trees with
    | endAt atom => exact ⟨⟨[], rfl, rfl⟩, .endAt atom⟩
    | cons head tail =>
      have ⟨headShape, tailShape⟩ := Bool.and_eq_true_iff.mp shape
      have ⟨headArity, tailArity⟩ := Bool.and_eq_true_iff.mp arity
      have ⟨headOk, tailOk⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨proof, first, singleton, firstRoute⟩ := route_step ready pool head headShape
        headArity headOk (fun _ member => available (List.mem_append_left _ member))
      obtain ⟨rest, restRoute⟩ := route_forest ready pool tail tailShape tailArity tailOk
        (fun _ member => available (List.mem_append_right _ member))
      refine ⟨first.append rest, ?_⟩
      change ForestRouting ctx pool.proofs (.cons head tail) (first.proofs ++ rest.proofs)
      rw [singleton]
      exact .cons firstRoute restRoute
  termination_by structural trees
end

theorem stop_lookup {ctx : Context} {pool : List Appeal} {tree : Waterstep} {proof : Appeal}
    (routed : StepRouting ctx pool tree proof) (tag : tree.method = "STOP") :
    ∃ claim, clauseFormula tree.clause = some claim ∧
      pool.find? (fun p => p.claim == claim) = some proof := by
  cases routed with
  | stop _ _ formula first => exact ⟨_, formula, first⟩
  | split _ _ _ => exact False.elim ((by decide : ("SPLIT" : String) ≠ "STOP") tag)

theorem backward_witness {ctx : Context} {worlds : List World} {method : String}
    {extras : Extras} {old current : Goals}
    (accepted : sourceOk ctx worlds method extras old current = true)
    (arity : extras.records.arityOk ctx = true) (ready : Level6.SourceContext ctx)
    (pool : GoalVector ctx current) :
    ∃ output : GoalVector ctx old, ForestRouting ctx pool.proofs extras.records output.proofs := by
  obtain ⟨_, shape, roots, frontier, _, world, _, recomputed⟩ := source_spec.mp accepted
  have valid := (run_spec world extras.strategy _ _ _ recomputed).2
  cases roots
  exact route_forest ready pool extras.records shape arity valid
    (fun _ member => frontier ▸ member)

end Silmaril.Milawa.Level11.Waterfall.Proofs
