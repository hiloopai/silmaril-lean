module

public import Silmaril.Logic.Milawa.Level11.Elim.Witness

@[expose] public section

namespace Silmaril.Milawa.Level11.Elim.Proofs

private theorem specialize_cons (choice : Selection) (distinct : choice.carName ≠ choice.cdrName) :
    (consTerm (.var choice.carName) (.var choice.cdrName)).substitute (specializer choice) =
      reassembled (.var choice.name) := by
  have ne : (choice.cdrName == choice.carName) = false := beq_eq_false_iff_ne.mpr (Ne.symm distinct)
  simp [specializer, consTerm, reassembled, Term.substitute, Arguments.substitute, List.lookup,
    ne]

mutual
  private theorem specialize_term (choice : Selection) (distinct : choice.carName ≠ choice.cdrName)
      (term : Term) (aFresh : choice.carName ∉ freeVars term) (dFresh : choice.cdrName ∉ freeVars term) :
      (replaceTerm (.var choice.name) (consTerm (.var choice.carName) (.var choice.cdrName))
        term).substitute (specializer choice) =
      replaceTerm (.var choice.name) (reassembled (.var choice.name)) term := by
    cases term with
    | var name =>
      by_cases selected : name = choice.name
      · subst name
        simpa only [replaceTerm, ↓reduceIte] using specialize_cons choice distinct
      · have aNe : name ≠ choice.carName := fun h => aFresh (by simp [freeVars, h])
        have dNe : name ≠ choice.cdrName := fun h => dFresh (by simp [freeVars, h])
        have aNo : (name == choice.carName) = false := beq_eq_false_iff_ne.mpr aNe
        have dNo : (name == choice.cdrName) = false := beq_eq_false_iff_ne.mpr dNe
        simp [replaceTerm, Term.substitute, selected, specializer, List.lookup, aNo, dNo]
    | quote _ => simp [replaceTerm, Term.substitute]
    | call fn args =>
      simpa [replaceTerm, Term.substitute, freeVars] using
        congrArg (Term.call fn) (specialize_args choice distinct args aFresh dFresh)
    | lambda formals body actuals =>
      simpa [replaceTerm, Term.substitute, freeVars] using
        congrArg (Term.lambda formals body) (specialize_args choice distinct actuals aFresh dFresh)

  private theorem specialize_args (choice : Selection) (distinct : choice.carName ≠ choice.cdrName)
      (args : Arguments) (aFresh : choice.carName ∉ freeVarsArgs args)
      (dFresh : choice.cdrName ∉ freeVarsArgs args) :
      (replaceArgs (.var choice.name) (consTerm (.var choice.carName) (.var choice.cdrName))
        args).substitute (specializer choice) =
      replaceArgs (.var choice.name) (reassembled (.var choice.name)) args := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [freeVarsArgs, List.mem_append, not_or] at aFresh dFresh
      simp [replaceArgs, Arguments.substitute, specialize_term choice distinct head aFresh.1 dFresh.1,
        specialize_args choice distinct tail aFresh.2 dFresh.2]
end

private theorem substitute_disjoin (sigma : Substitution) (head : Term) (tail : Clause) :
    (Level1.disjoin (literal head) (tail.map literal)).substitute sigma =
      Level1.disjoin (literal (head.substitute sigma)) ((tail.map (Term.substitute sigma)).map literal) := by
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih =>
    simp only [List.map_cons, Level1.disjoin, Formula.substitute, ih]
    rfl

private theorem substitute_clause (sigma : Substitution) (clause : Clause) :
    clauseFormula (clause.map (Term.substitute sigma)) =
      (clauseFormula clause).map (Formula.substitute sigma) := by
  cases clause with
  | nil => rfl
  | cons head tail => exact congrArg some (substitute_disjoin sigma head tail).symm

theorem specialization_eq (choice : Selection) (clause : Clause)
    (aFresh : choice.carName ∉ clause.flatMap freeVars)
    (dFresh : choice.cdrName ∉ clause.flatMap freeVars) (distinct : choice.carName ≠ choice.cdrName) :
    (clauseFormula (generalized choice clause)).map (Formula.substitute (specializer choice)) =
      clauseFormula (clause.map (replaceTerm (.var choice.name) (reassembled (.var choice.name)))) := by
  rw [← substitute_clause]
  congr 1
  simp only [generalized, List.map_map]
  apply List.map_congr_left
  intro term mem
  exact specialize_term choice distinct term
    (fun m => aFresh (List.mem_flatMap.mpr ⟨term, mem, m⟩))
    (fun m => dFresh (List.mem_flatMap.mpr ⟨term, mem, m⟩))

end Silmaril.Milawa.Level11.Elim.Proofs
