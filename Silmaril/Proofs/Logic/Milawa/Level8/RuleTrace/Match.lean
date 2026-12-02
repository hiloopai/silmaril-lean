module

public import Silmaril.Logic.Milawa.Level8.RuleTrace.Match.Defs

public section

namespace Silmaril.Milawa.Level8.RuleTrace.Proofs

theorem submap_iff (small large : Substitution) :
    submap small large = true ↔ Submap small large := by
  rw [submap, List.all_eq_true]
  constructor
  · intro all key term found
    obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp found
    have member : (key, term) ∈ small := by rw [split]; simp
    exact (beq_iff_eq.mp (all (key, term) member)).symm.trans found
  · intro agrees pair member
    cases found : small.lookup pair.1 with
    | none =>
      have missing := List.lookup_eq_none_iff.mp found pair member
      simp at missing
    | some term =>
      exact beq_iff_eq.mpr (found.trans (agrees pair.1 term found).symm)

private theorem submap_fresh {initial supplied : Substitution} {key : String} {term : Term}
    (fresh : initial.lookup key = none) :
    Submap ((key, term) :: initial) supplied ↔
      Submap initial supplied ∧ supplied.lookup key = some term := by
  constructor
  · intro agrees
    refine ⟨?_, agrees key term (by simp)⟩
    intro k t found
    have different : k ≠ key := by
      intro eq
      subst k
      simp [fresh] at found
    exact agrees k t (by simpa [List.lookup, beq_false_of_ne different] using found)
  · rintro ⟨agrees, keyBinding⟩ k t found
    by_cases eq : k = key
    · subst k
      rw [List.lookup_cons_self] at found
      exact keyBinding.trans found
    · exact agrees k t (by simpa [List.lookup, beq_false_of_ne eq] using found)

mutual
  theorem patmatch_iff (initial supplied : Substitution) (pattern target : Term) :
      (∃ result, patmatch initial pattern target = some result ∧ Submap result supplied) ↔
        Submap initial supplied ∧ PatternInstance supplied pattern target := by
    cases pattern with
    | quote value =>
      by_cases eq : target = .quote value <;>
        simp [patmatch, PatternInstance, eq]
    | var key =>
      cases found : initial.lookup key with
      | none => simp [patmatch, PatternInstance, found, submap_fresh found]
      | some bound =>
        by_cases eq : target = bound
        · subst target
          simp [patmatch, PatternInstance, found]
          exact fun agrees => agrees key bound found
        · simp [patmatch, PatternInstance, found, eq]
          intro agrees maps
          exact eq (Option.some.inj (maps.symm.trans (agrees key bound found)))
    | call name args =>
      cases target with
      | call other actuals =>
        by_cases eq : name = other
        · subst other
          simpa [patmatch, PatternInstance] using patmatch_args_iff initial supplied args actuals
        · simp [patmatch, PatternInstance, eq]
      | var _ | quote _ | lambda _ _ _ => simp [patmatch, PatternInstance]
    | lambda _ _ _ =>
      cases target <;> simp [patmatch, PatternInstance]
  termination_by structural pattern

  theorem patmatch_args_iff (initial supplied : Substitution) (pattern target : Arguments) :
      (∃ result, patmatchArgs initial pattern target = some result ∧ Submap result supplied) ↔
        Submap initial supplied ∧ ArgsInstance supplied pattern target := by
    cases pattern with
    | nil => cases target <;> simp [patmatchArgs, ArgsInstance]
    | cons head tail =>
      cases target with
      | nil => simp [patmatchArgs, ArgsInstance]
      | cons actual rest =>
        simp only [patmatchArgs, ArgsInstance]
        constructor
        · rintro ⟨result, matched, agrees⟩
          cases found : patmatch initial head actual with
          | none => simp [found] at matched
          | some next =>
            have tailMatch := (patmatch_args_iff next supplied tail rest).mp
              ⟨result, by simpa [found] using matched, agrees⟩
            have headMatch := (patmatch_iff initial supplied head actual).mp ⟨next, found, tailMatch.1⟩
            exact ⟨headMatch.1, headMatch.2, tailMatch.2⟩
        · rintro ⟨agrees, first, remaining⟩
          obtain ⟨next, found, nextSubmap⟩ :=
            (patmatch_iff initial supplied head actual).mpr ⟨agrees, first⟩
          obtain ⟨result, tailEq, resultSubmap⟩ :=
            (patmatch_args_iff next supplied tail rest).mpr ⟨nextSubmap, remaining⟩
          exact ⟨result, by simp [found, tailEq], resultSubmap⟩
  termination_by structural pattern
end

theorem patternMatches_iff (pattern target : Term) (sigma : Substitution) :
    patternMatches pattern target sigma = true ↔ PatternInstance sigma pattern target := by
  have sub : Submap [] sigma := by intro n t found; cases found
  have equivalence :
      (∃ result, patmatch [] pattern target = some result ∧ Submap result sigma) ↔
        PatternInstance sigma pattern target := by
    simpa [sub] using patmatch_iff [] sigma pattern target
  rw [← equivalence]
  cases found : patmatch [] pattern target <;> simp [patternMatches, found, submap_iff]

mutual
  theorem substitute_eq {sigma : Substitution} (pattern : Term) {target : Term}
      (matched : PatternInstance sigma pattern target) : pattern.substitute sigma = target := by
    cases pattern with
    | var name => simp [Term.substitute, show sigma.lookup name = some target from matched]
    | quote _ => exact matched.symm
    | call name args =>
      cases target with
      | call other actuals =>
        have ⟨same, inner⟩ := matched
        change Term.call name (args.substitute sigma) = .call other actuals
        rw [same, substitute_args_eq args inner]
      | var _ | quote _ | lambda _ _ _ => exact False.elim matched
    | lambda _ _ _ => cases target <;> exact False.elim matched
  termination_by structural pattern

  private theorem substitute_args_eq {sigma : Substitution} (pattern : Arguments) {target : Arguments}
      (matched : ArgsInstance sigma pattern target) : pattern.substitute sigma = target := by
    cases pattern with
    | nil => cases target with
      | nil => rfl
      | cons _ _ => exact False.elim matched
    | cons head tail =>
      cases target with
      | nil => exact False.elim matched
      | cons actual rest =>
        have ⟨first, more⟩ := matched
        change Arguments.cons (head.substitute sigma) (tail.substitute sigma) = .cons actual rest
        rw [substitute_eq head first, substitute_args_eq tail more]
  termination_by structural pattern
end

end Silmaril.Milawa.Level8.RuleTrace.Proofs
