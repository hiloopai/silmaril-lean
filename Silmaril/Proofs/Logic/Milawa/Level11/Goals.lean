module

public import Silmaril.Logic.Milawa.Level11.Goals.Defs

public section

namespace Silmaril.Milawa.Level11.Proofs

theorem clauseFormula_arity {ctx : Context} {clause : Clause} {f : Formula}
    (terms : clause.all (termAt ctx) = true) (claim : clauseFormula clause = some f) :
    f.wellFormed ctx.hasArity = true := by
  cases clause with
  | nil => cases claim
  | cons head tail =>
    have headTail := Bool.and_eq_true_iff.mp terms
    cases tail with
    | nil =>
      cases claim
      simpa [literal, Formula.wellFormed, Term.wellFormed, termAt, Level1.disjoin] using headTail.1
    | cons next tail =>
      cases claim
      simp only [List.map_cons, Level1.disjoin, Formula.wellFormed, Bool.and_eq_true_iff]
      exact ⟨by simpa [literal, Formula.wellFormed, Term.wellFormed, termAt] using headTail.1,
        clauseFormula_arity (clause := next :: tail) headTail.2 rfl⟩

end Silmaril.Milawa.Level11.Proofs
