module

public import Silmaril.Logic.Milawa.Level11.Bridges.Defs

public section

namespace Silmaril.Milawa.Level11.Rewrite.Proofs

theorem compileFormula_arity {ctx : Context} {f : Formula}
    (codeOk : termAt ctx (compileFormula f) = true) : f.wellFormed ctx.hasArity = true := by
  induction f with
  | pequal lhs rhs =>
    simp [termAt, compileFormula, call2, Term.wellFormed, Arguments.wellFormed,
      Arguments.length, Formula.wellFormed] at codeOk ⊢
    exact codeOk.2
  | pnot child ih =>
    simp [termAt, compileFormula, ifTerm, nilTerm, trueTerm, Term.wellFormed,
      Arguments.wellFormed, Arguments.length] at codeOk
    exact ih codeOk.2
  | por lhs rhs left right =>
    simp [termAt, compileFormula, ifTerm, trueTerm, Term.wellFormed, Arguments.wellFormed,
      Arguments.length] at codeOk
    exact Bool.and_eq_true_iff.mpr ⟨left codeOk.2.1, right codeOk.2.2⟩

end Silmaril.Milawa.Level11.Rewrite.Proofs
