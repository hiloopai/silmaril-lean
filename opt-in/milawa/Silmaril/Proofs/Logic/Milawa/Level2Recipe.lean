module

public import Silmaril.Logic.Milawa.Level2.Dag.Defs

public section

namespace Silmaril.Milawa.Level2.Proofs

private def Extends (before after : Bindings) : Prop :=
  ∀ i f, before.lookup i = some f → after.lookup i = some f

private theorem Extends.refl (bs : Bindings) : Extends bs bs := fun _ _ h => h

private theorem Extends.trans {a b c : Bindings} (ab : Extends a b) (bc : Extends b c) :
    Extends a c := fun i f h => bc i f (ab i f h)

private theorem instantiate_extends {before after : Bindings} (ext : Extends before after)
    (p : Pattern) {f : Formula} (h : p.instantiate before = some f) :
    p.instantiate after = some f := by
  induction p generalizing f with
  | var i => exact ext i f h
  | neg p ih =>
    simp only [Pattern.instantiate, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [Pattern.instantiate, ih ha]
  | disj p q ihp ihq =>
    simp only [Pattern.instantiate, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [Pattern.instantiate, ihp ha, ihq hb]

private theorem matchFormula_spec (p : Pattern) {before after : Bindings} {f : Formula}
    (h : p.matchFormula before f = some after) :
    Extends before after ∧ p.instantiate after = some f := by
  induction p generalizing before after f with
  | var i =>
    cases value : before.lookup i with
    | none =>
      simp [Pattern.matchFormula, value] at h
      subst after
      constructor
      · intro j g found
        by_cases eq : j = i
        · simp [eq, value] at found
        · simpa [List.lookup_cons, beq_false_of_ne eq] using found
      · simp [Pattern.instantiate]
    | some g =>
      by_cases eq : g = f
      · simp [Pattern.matchFormula, value, eq] at h
        subst after
        exact ⟨Extends.refl before, by simpa [Pattern.instantiate, eq] using value⟩
      · simp [Pattern.matchFormula, value, eq] at h
  | neg p ih =>
    cases f <;> simp [Pattern.matchFormula] at h
    obtain ⟨ext, sound⟩ := ih h
    exact ⟨ext, by simp [Pattern.instantiate, sound]⟩
  | disj p q ihp ihq =>
    cases f with
    | pequal | pnot => simp [Pattern.matchFormula] at h
    | por a b =>
      simp only [Pattern.matchFormula, bind, Option.bind_eq_some_iff] at h
      obtain ⟨mid, hp, hq⟩ := h
      obtain ⟨extp, left⟩ := ihp hp
      obtain ⟨extq, right⟩ := ihq hq
      exact ⟨extp.trans extq, by simp [Pattern.instantiate, instantiate_extends extq p left, right]⟩

private theorem matchPremises_spec (patterns : List Pattern) {before after : Bindings}
    {conclusions : List Formula} (h : matchPremises before patterns conclusions = some after) :
    Extends before after ∧ patterns.mapM (Pattern.instantiate after) = some conclusions := by
  induction patterns generalizing before after conclusions with
  | nil =>
    cases conclusions <;> simp [matchPremises] at h
    subst after
    exact ⟨Extends.refl before, rfl⟩
  | cons p ps ih =>
    cases conclusions with
    | nil => simp [matchPremises] at h
    | cons f fs =>
      simp only [matchPremises, bind, Option.bind_eq_some_iff] at h
      obtain ⟨mid, hp, hs⟩ := h
      obtain ⟨extp, soundp⟩ := matchFormula_spec p hp
      obtain ⟨exts, sounds⟩ := ih hs
      exact ⟨extp.trans exts, by simp [List.mapM_cons, instantiate_extends exts p soundp, sounds]⟩

private theorem matchStep_spec {rule : Rule} {arity : String → Nat → Bool}
    {result : Formula} {inputs : List Formula} {extra : Option Substitution} {bs : Bindings}
    (h : rule.matchStepWithArity arity result inputs extra = some bs) :
    rule.result.instantiate bs = some result ∧
      rule.premises.mapM (Pattern.instantiate bs) = some inputs ∧
      ∃ supplied, rule.supplied.mapM (Pattern.instantiate bs) = some supplied ∧
        supplied.all (Formula.wellFormed arity) = true := by
  cases extra with
  | some => simp [Rule.matchStepWithArity] at h
  | none =>
    simp only [Rule.matchStepWithArity, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, bind, Option.bind_eq_some_iff] at h
    obtain ⟨first, found, last, matched, supplied, instantiated, h⟩ := h
    split at h
    · rename_i wf
      cases h
      obtain ⟨_, sound⟩ := matchFormula_spec rule.result found
      obtain ⟨ext, inputs⟩ := matchPremises_spec rule.premises matched
      exact ⟨instantiate_extends ext rule.result sound, inputs, supplied, instantiated, wf⟩
    · contradiction

private def evalPattern (env : Nat → Formula) : Pattern → Formula
  | .var i => env i
  | .neg p => .pnot (evalPattern env p)
  | .disj p q => .por (evalPattern env p) (evalPattern env q)

private def boundFormula (bs : Bindings) (i : Nat) : Formula :=
  (bs.lookup i).getD (.pequal (.quote .nil) (.quote .nil))

private theorem instantiate_sound {bs : Bindings} (p : Pattern) {f : Formula}
    (h : p.instantiate bs = some f) : evalPattern (boundFormula bs) p = f := by
  induction p generalizing f with
  | var i => simp [Pattern.instantiate] at h; simp [evalPattern, boundFormula, h]
  | neg p ih =>
    simp only [Pattern.instantiate, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨g, hg, rfl⟩ := h
    simp [evalPattern, ih hg]
  | disj p q ihp ihq =>
    simp only [Pattern.instantiate, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨g, hg, k, hk, rfl⟩ := h
    simp [evalPattern, ihp hg, ihq hk]

private theorem instantiateList_sound {bs : Bindings} (ps : List Pattern) {fs : List Formula}
    (h : ps.mapM (Pattern.instantiate bs) = some fs) : ps.map (evalPattern (boundFormula bs)) = fs := by
  induction ps generalizing fs with
  | nil => cases h; rfl
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨f, hf, fs, hfs, rfl⟩ := h
    simp [instantiate_sound p hf, ih hfs]

private abbrev GoodBinding (bs : Bindings) (arity : String → Nat → Bool) (i : Nat) : Prop :=
  ∃ f, bs.lookup i = some f ∧ f.wellFormed arity = true

private theorem bound_from_pattern {bs : Bindings} {arity : String → Nat → Bool} (p : Pattern)
    {f : Formula} (inst : p.instantiate bs = some f) (wf : f.wellFormed arity = true)
    {i : Nat} (mem : i ∈ p.variables) : GoodBinding bs arity i := by
  induction p generalizing f with
  | var j =>
    have eq : i = j := by simpa [Pattern.variables] using mem
    subst i
    exact ⟨f, inst, wf⟩
  | neg p ih =>
    simp only [Pattern.instantiate, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at inst
    obtain ⟨g, hg, rfl⟩ := inst
    exact ih hg wf mem
  | disj p q ihp ihq =>
    simp only [Pattern.instantiate, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at inst
    obtain ⟨g, hg, k, hk, rfl⟩ := inst
    simp only [Formula.wellFormed, Bool.and_eq_true] at wf
    rcases List.mem_append.mp (show i ∈ p.variables ++ q.variables from mem) with left | right
    · exact ihp hg wf.1 left
    · exact ihq hk wf.2 right

private theorem bound_from_patterns {bs : Bindings} {arity : String → Nat → Bool}
    (ps : List Pattern) {fs : List Formula} (inst : ps.mapM (Pattern.instantiate bs) = some fs)
    (wf : fs.all (Formula.wellFormed arity) = true) {i : Nat} (mem : i ∈ ps.flatMap Pattern.variables) :
    GoodBinding bs arity i := by
  induction ps generalizing fs with
  | nil => simp at mem
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at inst
    obtain ⟨f, hf, fs, hfs, rfl⟩ := inst
    simp only [List.all_cons, Bool.and_eq_true] at wf
    rcases List.mem_append.mp (show i ∈ p.variables ++ ps.flatMap Pattern.variables from mem) with head | tail
    · exact bound_from_pattern p hf wf.1 head
    · exact ih hfs wf.2 tail

private theorem instantiate_scoped {bs : Bindings} {arity : String → Nat → Bool}
    (p : Pattern) (good : ∀ i ∈ p.variables, GoodBinding bs arity i) :
    p.instantiate bs = some (evalPattern (boundFormula bs) p) ∧
      (evalPattern (boundFormula bs) p).wellFormed arity = true := by
  induction p with
  | var i =>
    obtain ⟨f, found, wf⟩ := good i (by simp [Pattern.variables])
    simp [Pattern.instantiate, evalPattern, boundFormula, found, wf]
  | neg p ih =>
    obtain ⟨inst, wf⟩ := ih good
    simp [Pattern.instantiate, evalPattern, inst, Formula.wellFormed, wf]
  | disj p q ihp ihq =>
    obtain ⟨instp, wfp⟩ := ihp (fun i hi => good i (List.mem_append_left _ hi))
    obtain ⟨instq, wfq⟩ := ihq (fun i hi => good i (List.mem_append_right _ hi))
    simp [Pattern.instantiate, evalPattern, instp, instq, Formula.wellFormed, wfp, wfq]

private theorem propositional_sound (ctx : Context) (arity : String → Nat → Bool)
    (env : Nat → Formula) (rule : PropositionalRule) (p : Pattern) (ps : List Pattern)
    (shape : rule.matches p ps = true) (wf : (evalPattern env p).wellFormed arity = true) :
    checkStepWithArity ctx arity rule.method (evalPattern env p) (ps.map (evalPattern env)) none = true := by
  fun_cases PropositionalRule.matches rule p ps <;>
    simp_all [PropositionalRule.matches, PropositionalRule.method, evalPattern, checkStepWithArity]

mutual
  private theorem recipe_sound {ctx : Context} {arity : String → Nat → Bool}
      {bs : Bindings} {inputs : List Pattern} {scope : List Nat}
      (valid : ∀ i ∈ scope, GoodBinding bs arity i) (recipe : Recipe) {p : Pattern}
      (h : recipe.checkPattern inputs scope = some p) :
      recipe.checkConclusion ctx arity bs (inputs.map (evalPattern (boundFormula bs))) =
        some (evalPattern (boundFormula bs) p) := by
    cases recipe with
    | input i =>
      simpa [Recipe.checkPattern, Recipe.checkConclusion] using congrArg
        (Option.map (evalPattern (boundFormula bs))) h
    | step rule result children =>
      simp only [Recipe.checkPattern, bind, Option.bind_eq_some_iff] at h
      obtain ⟨ps, hp, h⟩ := h
      split at h
      · rename_i good
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at good
        cases h
        obtain ⟨inst, wf⟩ := instantiate_scoped p (fun i hi => valid i (good.1 i hi))
        have primitive := propositional_sound ctx arity (boundFormula bs) rule p ps good.2 wf
        simp [Recipe.checkConclusion, inst, recipes_sound valid children hp, primitive]
      · contradiction

  private theorem recipes_sound {ctx : Context} {arity : String → Nat → Bool}
      {bs : Bindings} {inputs : List Pattern} {scope : List Nat}
      (valid : ∀ i ∈ scope, GoodBinding bs arity i) (recipes : List Recipe) {ps : List Pattern}
      (h : Recipe.checkPatterns inputs scope recipes = some ps) :
      Recipe.checkConclusions ctx arity bs (inputs.map (evalPattern (boundFormula bs))) recipes =
        some (ps.map (evalPattern (boundFormula bs))) := by
    cases recipes with
    | nil => cases h; rfl
    | cons r rs =>
      simp only [Recipe.checkPatterns, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨p, hp, ps, hps, rfl⟩ := h
      simp [Recipe.checkConclusions, recipe_sound valid r hp, recipes_sound valid rs hps]
end

/-- A symbolic recipe check and the concrete source match instantiate every
primitive check, using well-formed already-proved premises and checked supplied
formulas in the same arity table. -/
theorem certified_recipe {ctx : Context} {rule : Rule} (valid : rule.HasRecipe)
    {result : Formula} {inputs : List Formula} {extra : Option Substitution}
    {bs : Bindings} {arity : String → Nat → Bool}
    (matched : rule.matchStepWithArity arity result inputs extra = some bs)
    (wellFormed : inputs.all (Formula.wellFormed arity) = true) :
    rule.recipe.checkConclusion ctx arity bs inputs = some result := by
  obtain ⟨exactResult, exactInputs, supplied, exactSupplied, suppliedWf⟩ := matchStep_spec matched
  have good (i : Nat) (member : i ∈ rule.scope) : GoodBinding bs arity i := by
    simp only [Rule.scope, List.flatMap_append, List.mem_append] at member
    rcases member with left | right
    · exact bound_from_patterns rule.premises exactInputs wellFormed left
    · exact bound_from_patterns rule.supplied exactSupplied suppliedWf right
  simpa [instantiate_sound rule.result exactResult, instantiateList_sound rule.premises exactInputs]
    using (recipe_sound (ctx := ctx) good rule.recipe valid)

end Silmaril.Milawa.Level2.Proofs
