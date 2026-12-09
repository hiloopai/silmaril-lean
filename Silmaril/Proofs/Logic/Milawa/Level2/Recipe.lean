module

public import Silmaril.Logic.Milawa.Level2.Rules.Defs
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level2.Proofs

mutual
  private theorem term_syntax_of_arity {arity : String → Nat → Bool} {scope : String → Bool}
      (term : Term) (h : term.wellFormed arity scope = true) :
      term.wellFormed (fun _ _ => true) scope = true := by
    cases term with
    | var | quote => exact h
    | call name args =>
      simp only [Term.wellFormed, Bool.and_eq_true, Bool.and_true] at h ⊢
      exact ⟨h.1.1, args_syntax_of_arity args h.2⟩
    | lambda formals body args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, term_syntax_of_arity body h.1.2⟩, args_syntax_of_arity args h.2⟩

  private theorem args_syntax_of_arity {arity : String → Nat → Bool} {scope : String → Bool}
      (args : Arguments) (h : args.wellFormed arity scope = true) :
      args.wellFormed (fun _ _ => true) scope = true := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at h ⊢
      exact ⟨term_syntax_of_arity head h.1, args_syntax_of_arity tail h.2⟩
end

theorem syntax_of_arity {arity : String → Nat → Bool} {f : Formula}
    (h : f.wellFormed arity = true) : f.syntaxOk = true := by
  unfold Formula.syntaxOk
  induction f with
  | pequal lhs rhs =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at h ⊢
    exact ⟨term_syntax_of_arity lhs h.1, term_syntax_of_arity rhs h.2⟩
  | pnot arg ih => exact ih h
  | por a b iha ihb =>
    simp only [Formula.wellFormed, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩

private theorem primitive_step (ctx : Context) (env : Nat → Formula) (rule : Primitive)
    (result : Pattern) (premises : List Pattern) (matched : rule.matches result premises = true)
    (wf : (result.substitute env).wellFormed ctx.hasArity = true) :
    Level1.step ctx rule.method (result.substitute env) (premises.map (Pattern.substitute env))
      .none = true := by
  have syntaxOk := syntax_of_arity wf
  unfold Primitive.matches at matched
  split at matched <;>
    simp_all [Primitive.method, Pattern.substitute, Level1.step, Formula.wellFormed]

private theorem pattern_wf {ctx : Context} {env : Nat → Formula} (pat : Pattern)
    (wf : ∀ i ∈ pat.variables, (env i).wellFormed ctx.hasArity = true) :
    (pat.substitute env).wellFormed ctx.hasArity = true := by
  induction pat with
  | var i => exact wf i (by simp [Pattern.variables])
  | neg p ih => exact ih wf
  | disj p q ihp ihq =>
    simp only [Pattern.variables, List.mem_append] at wf
    simp [Pattern.substitute, Formula.wellFormed,
      ihp (fun i hi => wf i (.inl hi)), ihq (fun i hi => wf i (.inr hi))]

private theorem variable_wf {ctx : Context} {env : Nat → Formula} (pat : Pattern)
    (wf : (pat.substitute env).wellFormed ctx.hasArity = true)
    {i : Nat} (mem : i ∈ pat.variables) : (env i).wellFormed ctx.hasArity = true := by
  induction pat with
  | var j =>
    simp only [Pattern.variables, List.mem_singleton] at mem
    subst j
    exact wf
  | neg p ih => exact ih wf mem
  | disj p q ihp ihq =>
    simp only [Pattern.variables, List.mem_append] at mem
    simp only [Pattern.substitute, Formula.wellFormed, Bool.and_eq_true] at wf
    exact mem.elim (ihp wf.1) (ihq wf.2)

private theorem forest_mem_checked {ctx : Context} {appeals : List Level1.Appeal}
    (checked : Level1.Appeal.checkForest ctx appeals = true) {a : Level1.Appeal}
    (mem : a ∈ appeals) : a.checkTree ctx = true := by
  induction appeals with
  | nil => simp at mem
  | cons b bs ih =>
    simp only [Level1.Appeal.checkForest, Bool.and_eq_true] at checked
    obtain rfl | mem := List.mem_cons.mp mem
    · exact checked.1
    · exact ih checked.2 mem

mutual
  private theorem expand_checked {ctx : Context} {env : Nat → Formula}
      {patterns : List Pattern} {scope : List Nat} {inputs : List Level1.Appeal}
      (claims : inputs.map Level1.Appeal.claim = patterns.map (Pattern.substitute env))
      (inputChecked : Level1.Appeal.checkForest ctx inputs = true)
      (scopeWf : ∀ i ∈ scope, (env i).wellFormed ctx.hasArity = true)
      (recipe : Recipe) {result : Pattern} (checked : recipe.check patterns scope = some result) :
      ∃ appeal, recipe.expand env inputs = some appeal ∧
        appeal.claim = result.substitute env ∧ appeal.checkTree ctx = true := by
    cases recipe with
    | input index =>
      have patIndex : patterns[index]? = some result := checked
      have inputIndex := congrArg (fun claims : List Formula => claims[index]?) claims
      simp only [List.getElem?_map, patIndex, Option.map_some] at inputIndex
      cases hi : inputs[index]? with
      | none => simp [hi] at inputIndex
      | some a =>
        refine ⟨a, hi, ?_, forest_mem_checked inputChecked (List.mem_of_getElem? hi)⟩
        simpa [hi] using inputIndex
    | step rule f children =>
      cases hc : Recipe.checkList patterns scope children with
      | none => simp [Recipe.check, hc] at checked
      | some ps =>
        rw [Recipe.check, hc] at checked
        change (if f.variables.all (scope.contains ·) && rule.matches f ps then
          some f else none) = some result at checked
        split at checked
        · rename_i checks
          simp only [Bool.and_eq_true] at checks
          have same := Option.some.inj checked
          subst result
          obtain ⟨proofs, expanded, childClaims, childChecks⟩ :=
            expand_list_checked claims inputChecked scopeWf children hc
          have wf := pattern_wf f fun i hi =>
            scopeWf i (List.contains_iff_mem.mp (List.all_eq_true.mp checks.1 i hi))
          refine ⟨.node rule.method (f.substitute env) proofs .none, ?_, rfl, ?_⟩
          · simp [Recipe.expand, expanded]
          · simp only [Level1.Appeal.checkTree, childClaims, childChecks, Bool.and_true]
            exact primitive_step ctx env rule f ps checks.2 wf
        · contradiction

  private theorem expand_list_checked {ctx : Context} {env : Nat → Formula}
      {patterns : List Pattern} {scope : List Nat} {inputs : List Level1.Appeal}
      (claims : inputs.map Level1.Appeal.claim = patterns.map (Pattern.substitute env))
      (inputChecked : Level1.Appeal.checkForest ctx inputs = true)
      (scopeWf : ∀ i ∈ scope, (env i).wellFormed ctx.hasArity = true)
      (recipes : List Recipe) {results : List Pattern}
      (checked : Recipe.checkList patterns scope recipes = some results) :
      ∃ appeals, Recipe.expandList env inputs recipes = some appeals ∧
        appeals.map Level1.Appeal.claim = results.map (Pattern.substitute env) ∧
        Level1.Appeal.checkForest ctx appeals = true := by
    cases recipes with
    | nil =>
      cases checked
      exact ⟨[], rfl, rfl, rfl⟩
    | cons r rs =>
      cases hr : r.check patterns scope <;> cases hrs : Recipe.checkList patterns scope rs <;>
        simp [Recipe.checkList, hr, hrs] at checked
      subst results
      obtain ⟨a, ha, claim, check⟩ := expand_checked claims inputChecked scopeWf r hr
      obtain ⟨as, has, aClaims, checks⟩ := expand_list_checked claims inputChecked scopeWf rs hrs
      exact ⟨a :: as, by simp [Recipe.expandList, ha, has], by simp [claim, aClaims],
        by simp [Level1.Appeal.checkForest, check, checks]⟩
end

theorem expand_matched {ctx : Context} {rule : Rule} {env : Nat → Formula}
    (certified : rule.certified = true) {f : Formula} {inputs : List Level1.Appeal}
    (result : rule.result.substitute env = f)
    (premises : rule.premises.map (Pattern.substitute env) = inputs.map Level1.Appeal.claim)
    (supplied : ∀ i ∈ rule.supplied, (env i).wellFormed ctx.hasArity = true)
    (checked : Level1.Appeal.checkForest ctx inputs = true) :
    ∃ witness, rule.recipe.expand env inputs = some witness ∧ Level1.level.Accepts ctx witness f := by
  have recipeOk : rule.recipe.check rule.premises rule.scope = some rule.result := by
    simp only [Rule.certified, Bool.and_eq_true, decide_eq_true_eq] at certified
    exact certified.2
  have scopeWf : ∀ i ∈ rule.scope, (env i).wellFormed ctx.hasArity = true := by
    intro i hi
    simp only [Rule.scope, List.mem_append, List.mem_flatMap] at hi
    rcases hi with ⟨p, hp, hi⟩ | hi
    · have mf : p.substitute env ∈ inputs.map Level1.Appeal.claim := by
        rw [← premises]
        exact List.mem_map_of_mem hp
      obtain ⟨child, mem, eq⟩ := List.mem_map.mp mf
      have accepted : Level1.level.Accepts ctx child (p.substitute env) :=
        Level1.accepts_iff.mpr ⟨forest_mem_checked checked mem, eq⟩
      exact variable_wf p (Level1.derives_wellFormed (Level1.level_contract accepted)) hi
    · exact supplied i hi
  obtain ⟨witness, he, shape, accepted⟩ :=
    expand_checked premises.symm checked scopeWf rule.recipe recipeOk
  exact ⟨witness, he, Level1.accepts_iff.mpr ⟨accepted, shape.trans result⟩⟩

end Silmaril.Milawa.Level2.Proofs
