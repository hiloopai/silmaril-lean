module

public import Silmaril.Logic.Milawa.Level2.Rules.Defs

public section

namespace Silmaril.Milawa.Level2.Proofs

private def Agrees (env : Nat → Formula) (bindings : Bindings) : Prop :=
  ∀ i f, (i, f) ∈ bindings → env i = f

private theorem agrees_append {env : Nat → Formula} {left right : Bindings}
    (h : Agrees env (left ++ right)) : Agrees env left ∧ Agrees env right :=
  ⟨fun i f mem => h i f (List.mem_append_left right mem),
   fun i f mem => h i f (List.mem_append_right left mem)⟩

private theorem substitute_of_capture (pat : Pattern) {env : Nat → Formula}
    {f : Formula} {bindings : Bindings} (capture : pat.capture f = some bindings)
    (agrees : Agrees env bindings) : pat.substitute env = f := by
  induction pat generalizing f bindings with
  | var i =>
    simp only [Pattern.capture, Option.some.injEq] at capture
    subst bindings
    exact agrees i f (by simp)
  | neg p ih =>
    cases f with
    | pequal | por => simp [Pattern.capture] at capture
    | pnot f => exact congrArg Formula.pnot (ih capture agrees)
  | disj p q ihp ihq =>
    cases f with
    | pequal | pnot => simp [Pattern.capture] at capture
    | por left right =>
      cases hl : p.capture left <;> cases hr : q.capture right <;>
        simp [Pattern.capture, hl, hr] at capture
      subst bindings
      obtain ⟨ha, hb⟩ := agrees_append agrees
      change Formula.por (p.substitute env) (q.substitute env) = Formula.por left right
      rw [ihp hl ha, ihq hr hb]

private theorem substitute_of_captureList (pats : List Pattern) {env : Nat → Formula}
    {fs : List Formula} {bindings : Bindings} (capture : captureList pats fs = some bindings)
    (agrees : Agrees env bindings) : pats.map (Pattern.substitute env) = fs := by
  induction pats generalizing fs bindings with
  | nil => cases fs <;> simp_all [captureList]
  | cons p ps ih =>
    cases fs with
    | nil => simp [captureList] at capture
    | cons f fs =>
      cases hp : p.capture f <;> cases hs : captureList ps fs <;>
        simp [captureList, hp, hs] at capture
      subst bindings
      obtain ⟨ha, hb⟩ := agrees_append agrees
      simp [substitute_of_capture p hp ha, ih hs hb]

private theorem capture_substitute (pat : Pattern) (env : Nat → Formula) :
    pat.capture (pat.substitute env) = some (pat.variables.map fun i => (i, env i)) := by
  induction pat <;> simp [Pattern.capture, Pattern.substitute, Pattern.variables, *]

private theorem captureList_substitute (pats : List Pattern) (env : Nat → Formula) :
    captureList pats (pats.map (Pattern.substitute env)) =
      some ((pats.flatMap Pattern.variables).map fun i => (i, env i)) := by
  induction pats <;> simp [captureList, capture_substitute, *]

private theorem lookup_map (indices : List Nat) (env : Nat → Formula) {i : Nat}
    (mem : i ∈ indices) : (indices.map fun j => (j, env j)).lookup i = some (env i) := by
  induction indices with
  | nil => simp at mem
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp
    · have neq : (i == j) = false := by simpa using h
      simp [List.lookup_cons, neq, ih ((List.mem_cons.mp mem).resolve_left h)]

theorem matchStep_spec {rule : Rule} {ctx : Context} {method : String} {f : Formula}
    {premises : List Formula} {nilExtras : Bool} {env : Nat → Formula}
    (matched : rule.matchStep ctx method f premises nilExtras = some env) :
    method = rule.name ∧ nilExtras = true ∧ rule.result.substitute env = f ∧
      rule.premises.map (Pattern.substitute env) = premises ∧
      ∀ i ∈ rule.supplied, (env i).wellFormed ctx.hasArity = true := by
  unfold Rule.matchStep at matched
  by_cases tag : method = rule.name <;> cases nilExtras <;> simp [tag] at matched
  cases hc : captureList (rule.result :: rule.premises) (f :: premises) <;> simp [hc] at matched
  obtain ⟨⟨consistent, supplied⟩, rfl⟩ := matched
  have shape := substitute_of_captureList _ hc consistent
  simp only [List.map_cons, List.cons.injEq] at shape
  exact ⟨tag, rfl, shape.1, shape.2, supplied⟩

theorem check_iff_source {rule : Rule} (certified : rule.certified = true) (ctx : Context)
    (method : String) (result : Formula) (premises : List Formula) (nilExtras : Bool) :
    rule.check ctx method result premises nilExtras = true ↔
      rule.SourceAccepts ctx method result premises nilExtras := by
  constructor
  · intro accepted
    obtain ⟨env, matched⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨tag, extras, output, inputs, supplied⟩ := matchStep_spec matched
    exact ⟨tag, extras, env, output, inputs, supplied⟩
  · rintro ⟨rfl, rfl, env, rfl, rfl, supplied⟩
    have inResult : ∀ i ∈ rule.supplied, i ∈ rule.result.variables := by
      simp only [Rule.certified, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at certified
      exact certified.1
    let vars := (rule.result :: rule.premises).flatMap Pattern.variables
    let bindings : Bindings := vars.map fun i => (i, env i)
    have agree (i : Nat) (hi : i ∈ vars) :
        bindings.environment (rule.result.substitute env) i = env i := by
      simp [Bindings.environment, bindings, lookup_map vars env hi]
    have consistent :
        (bindings.all fun (index, formula) =>
          decide (bindings.environment (rule.result.substitute env) index = formula)) = true := by
      apply List.all_eq_true.mpr
      intro pair hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      simpa using agree i hi
    have suppliedOk :
        (rule.supplied.all fun i =>
          (bindings.environment (rule.result.substitute env) i).wellFormed ctx.hasArity) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      rw [agree i (List.mem_append_left _ (inResult i hi))]
      exact supplied i hi
    change (rule.matchStep ctx rule.name (rule.result.substitute env)
      ((rule.result :: rule.premises).map (Pattern.substitute env)).tail true).isSome = true
    simp only [Rule.matchStep, bne_self_eq_false, Bool.not_true, Bool.or_self,
      List.map_cons, List.tail_cons]
    change ((captureList (rule.result :: rule.premises)
      ((rule.result :: rule.premises).map (Pattern.substitute env))).bind _).isSome = true
    rw [captureList_substitute]
    change (if (bindings.all fun (i, f) => decide (bindings.environment
      (rule.result.substitute env) i = f)) && (rule.supplied.all fun i =>
      (bindings.environment (rule.result.substitute env) i).wellFormed ctx.hasArity) then
        some _ else none).isSome = true
    rw [consistent, suppliedOk]
    rfl

end Silmaril.Milawa.Level2.Proofs
