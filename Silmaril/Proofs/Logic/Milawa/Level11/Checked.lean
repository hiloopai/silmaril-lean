module

public import Silmaril.Logic.Milawa.Level11.Checked.Defs

public section

namespace Silmaril.Milawa.Level11.Proofs

mutual
  theorem termSyntax_of_arity {ctx : Context} {scope : String → Bool} {term : Term}
      (wf : term.wellFormed ctx.hasArity scope = true) :
      term.wellFormed (fun _ _ => true) scope = true := by
    cases term with
    | var _ | quote _ => exact wf
    | call _ args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨⟨wf.1.1, trivial⟩, argsSyntax_of_arity (args := args) wf.2⟩
    | lambda _ body actuals =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨⟨wf.1.1, termSyntax_of_arity (term := body) wf.1.2⟩,
        argsSyntax_of_arity (args := actuals) wf.2⟩

  theorem argsSyntax_of_arity {ctx : Context} {scope : String → Bool} {args : Arguments}
      (wf : args.wellFormed ctx.hasArity scope = true) :
      args.wellFormed (fun _ _ => true) scope = true := by
    cases args with
    | nil => rfl
    | cons term tail =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at wf ⊢
      exact ⟨termSyntax_of_arity (term := term) wf.1,
        argsSyntax_of_arity (args := tail) wf.2⟩
end


theorem formulaSyntax_of_arity {ctx : Context} {f : Formula}
    (wf : f.wellFormed ctx.hasArity = true) : f.syntaxOk = true := by
  induction f with
  | pequal lhs rhs =>
    simp only [Formula.wellFormed, Bool.and_eq_true_iff] at wf
    exact Bool.and_eq_true_iff.mpr ⟨termSyntax_of_arity wf.1, termSyntax_of_arity wf.2⟩
  | pnot arg ih => exact ih wf
  | por lhs rhs ihl ihr =>
    simp only [Formula.wellFormed, Bool.and_eq_true_iff] at wf
    exact Bool.and_eq_true_iff.mpr ⟨ihl wf.1, ihr wf.2⟩

end Silmaril.Milawa.Level11.Proofs
