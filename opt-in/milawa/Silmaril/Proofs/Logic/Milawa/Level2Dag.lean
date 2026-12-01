module

public import Silmaril.Logic.Milawa.Level2.Dag.Defs
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Logic.Milawa.Level2.Recipe.Thms
import Std.Data.HashMap.Lemmas

public section

namespace Silmaril.Milawa.Level2.Proofs

private abbrev listArity (table : ArityTable) (name : String) (count : Nat) : Bool :=
  table.lookup name == some count

private theorem indexedArity_eq (table : ArityTable) :
    indexedArity (indexArities table) = listArity table := by
  have lookup (name : String) : (indexArities table)[name]? = table.lookup name := by
    induction table with
    | nil => simp [indexArities]
    | cons entry tail ih =>
      rcases entry with ⟨key, value⟩
      simp only [indexArities, List.foldr_cons, Std.HashMap.getElem?_insert,
        List.lookup_cons] at *
      by_cases equal : name = key
      · simp [equal]
      · simp [beq_false_of_ne equal, beq_false_of_ne (Ne.symm equal), ih]
  funext name count
  simp [indexedArity, listArity, lookup]

private def ConclusionsDerivable (ctx : Context) (formulas : List Formula) : Prop :=
  ∀ f ∈ formulas, BaselineDerivable ctx f

private theorem exists_appeals {ctx : Context} {formulas : List Formula}
    (valid : ConclusionsDerivable ctx formulas) :
    ∃ proofs, Appeal.checkList ctx proofs = true ∧ proofs.map Appeal.conclusion = formulas := by
  induction formulas with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨proof, checked, conclusion⟩ := valid f (by simp)
    obtain ⟨proofs, checks, conclusions⟩ := ih (fun g mem => valid g (List.mem_cons_of_mem _ mem))
    exact ⟨proof :: proofs, by simp [Appeal.checkList, checked, checks], by simp [conclusion, conclusions]⟩

private theorem step_derivable {ctx : Context} {method : Method} {result : Formula}
    {premises : List Formula} {extras : Option Substitution}
    (checked : checkStep ctx method result premises extras = true)
    (valid : ConclusionsDerivable ctx premises) : BaselineDerivable ctx result := by
  obtain ⟨proofs, checks, conclusions⟩ := exists_appeals valid
  exact ⟨.node method result proofs extras, by simp [Appeal.check, conclusions, checked, checks], rfl⟩

mutual
  private theorem recipe_derivable {ctx : Context} {bindings : Bindings} {inputs : List Formula}
      (recipe : Recipe) (valid : ConclusionsDerivable ctx inputs)
      {f : Formula} (accepted : recipe.checkConclusion ctx (listArity ctx.arities) bindings inputs = some f) :
      BaselineDerivable ctx f := by
    cases recipe with
    | input index =>
      exact valid f (List.mem_of_getElem? (by simpa [Recipe.checkConclusion] using accepted))
    | step rule result premises =>
      simp only [Recipe.checkConclusion, bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨formula, _, conclusions, resolved, accepted⟩ := accepted
      split at accepted
      · rename_i checked
        cases accepted
        exact step_derivable checked (recipeList_derivable premises valid resolved)
      · contradiction

  private theorem recipeList_derivable {ctx : Context} {bindings : Bindings} {inputs : List Formula}
      (recipes : List Recipe) (valid : ConclusionsDerivable ctx inputs)
      {fs : List Formula} (accepted : Recipe.checkConclusions ctx (listArity ctx.arities) bindings inputs recipes = some fs) :
      ConclusionsDerivable ctx fs := by
    cases recipes with
    | nil =>
      cases accepted
      simp [ConclusionsDerivable]
    | cons head tail =>
      simp only [Recipe.checkConclusions, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at accepted
      obtain ⟨f, first, rest, next, rfl⟩ := accepted
      intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact recipe_derivable head valid first
      · exact recipeList_derivable tail valid next _ mem
end

private theorem node_derivable {ctx : Context} {node : DagNode} {premises : List Formula}
    (valid : ConclusionsDerivable ctx premises) (accepted : node.check ctx (listArity ctx.arities) premises = true) :
    BaselineDerivable ctx node.conclusion := by
  cases matched : ruleFor node.method with
  | none => exact step_derivable (by simpa [DagNode.check, matched, checkStep] using accepted) valid
  | some rule =>
    cases checkRule : rule.matchStepWithArity (listArity ctx.arities) node.conclusion premises node.extras with
    | none => simp [DagNode.check, matched, checkRule] at accepted
    | some bindings =>
      exact recipe_derivable rule.recipe valid (by simpa [DagNode.check, matched, checkRule] using accepted)

private theorem wellFormed_of_derivable {ctx : Context} {f : Formula}
    (valid : BaselineDerivable ctx f) : f.wellFormed (listArity ctx.arities) = true := by
  obtain ⟨proof, checked, rfl⟩ := valid
  cases proof with
  | node method result premises extras =>
    simp only [Appeal.check, checkStep, checkStepWithArity, Bool.and_eq_true] at checked
    exact checked.1.1

private theorem composed_derivable {ctx : Context} {node : DagNode} {premises : List Formula}
    (valid : ConclusionsDerivable ctx premises)
    (accepted : node.checkComposed ctx (listArity ctx.arities) premises = true) :
    BaselineDerivable ctx node.conclusion := by
  cases certified : certifiedRuleFor node.method with
  | none => exact node_derivable valid (by simpa [DagNode.checkComposed, certified] using accepted)
  | some recipe =>
    simp only [DagNode.checkComposed, certified] at accepted
    cases matchStep : recipe.val.matchStepWithArity (listArity ctx.arities)
        node.conclusion premises node.extras with
    | none => simp [matchStep] at accepted
    | some bindings =>
      have wf : premises.all (Formula.wellFormed (listArity ctx.arities)) = true :=
        List.all_eq_true.mpr fun f mem => wellFormed_of_derivable (valid f mem)
      exact recipe_derivable recipe.val.recipe valid (Level2.certified_recipe recipe.property matchStep wf)

private theorem lookup_derivable {ctx : Context} {prior : Array Formula}
    (valid : ConclusionsDerivable ctx prior.toList) {indices : List Nat} {formulas : List Formula}
    (lookup : indices.mapM (fun i => prior[i]?) = some formulas) :
    ConclusionsDerivable ctx formulas := by
  induction indices generalizing formulas with
  | nil => cases lookup; simp [ConclusionsDerivable]
  | cons index indices ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at lookup
    obtain ⟨formula, found, tail, rest, rfl⟩ := lookup
    intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact valid f (List.mem_of_getElem? (by simpa using found))
    · exact ih rest f mem

private theorem push_derivable {ctx : Context} {prior : Array Formula} {node : DagNode}
    {next : Array Formula} (valid : ConclusionsDerivable ctx prior.toList)
    (step : Dag.checkNode ctx (listArity ctx.arities) prior node = some next) :
    ConclusionsDerivable ctx next.toList := by
  simp only [Dag.checkNode, bind, Option.bind_eq_some_iff] at step
  obtain ⟨premises, lookup, step⟩ := step
  split at step
  · rename_i accepted
    cases step
    intro f mem
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact valid f mem
    · exact composed_derivable (lookup_derivable valid lookup) accepted
  · contradiction

private theorem cached_fact_checked {ctx : Context} {arity : String → Nat → Bool}
    {facts next : CheckedFacts ctx arity} {key : FactKey}
    (h : facts.ensure key = some next) : key.check ctx arity = true := by
  unfold CheckedFacts.ensure at h
  split at h
  · rename_i receipt _
    exact receipt.down
  · split at h
    · assumption
    · contradiction

private theorem fact_derivable {ctx : Context} {node : DagNode} {key : FactKey}
    (isFact : node.factKey = some key) (checked : key.check ctx (listArity ctx.arities) = true) :
    BaselineDerivable ctx node.conclusion := by
  fun_cases DagNode.factKey node <;> simp [DagNode.factKey] at isFact
  all_goals
    subst key
    exact step_derivable (by simpa [FactKey.check, FactKind.method, checkStep] using checked)
      (by simp [ConclusionsDerivable])

private theorem push_cached_derivable {ctx : Context}
    {prior next : Dag.Checked ctx (listArity ctx.arities)} {node : DagNode}
    (valid : ConclusionsDerivable ctx prior.formulas.toList)
    (step : Dag.checkCachedNode ctx (listArity ctx.arities) prior node = some next) :
    ConclusionsDerivable ctx next.formulas.toList := by
  cases kind : node.factKey with
  | none =>
    simp only [Dag.checkCachedNode, kind, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at step
    obtain ⟨fs, passed, rfl⟩ := step
    exact push_derivable valid passed
  | some key =>
    simp only [Dag.checkCachedNode, kind, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at step
    obtain ⟨facts, passed, rfl⟩ := step
    intro f mem
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact valid f mem
    · exact fact_derivable kind (cached_fact_checked passed)

private theorem fold_derivable {ctx : Context} {nodes : List DagNode}
    {prior next : Dag.Checked ctx (listArity ctx.arities)}
    (valid : ConclusionsDerivable ctx prior.formulas.toList)
    (folded : nodes.foldlM (Dag.checkCachedNode ctx (listArity ctx.arities)) prior = some next) :
    ConclusionsDerivable ctx next.formulas.toList := by
  induction nodes generalizing prior with
  | nil => cases folded; exact valid
  | cons node nodes ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at folded
    split at folded
    · contradiction
    · rename_i next step
      exact ih (push_cached_derivable valid step) folded

theorem dag_from_derivable {ctx : Context} {inputs : Array Formula} {dag : Dag} {formulas : List Formula}
    (valid : ∀ f ∈ inputs.toList, BaselineDerivable ctx f)
    (accepted : dag.checkFrom ctx inputs = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f := by
  rw [Dag.checkFrom, indexedArity_eq] at accepted
  simp only [Dag.checkFromWithArity, bind, Option.bind] at accepted
  split at accepted
  · contradiction
  · rename_i prior folded
    exact lookup_derivable (fold_derivable (prior := ⟨inputs, {}⟩) valid folded) accepted

theorem dag_derivable {ctx : Context} {dag : Dag} {formulas : List Formula}
    (accepted : dag.check ctx = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f :=
  dag_from_derivable (by simp) accepted

end Silmaril.Milawa.Level2.Proofs
