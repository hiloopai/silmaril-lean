module

public import Silmaril.Logic.Milawa.Level3.Fixed.Rules.Defs
public import Silmaril.Proofs.Logic.Milawa.Level3.LowerSteps

public section

namespace Silmaril.Milawa.Level3.Fixed.Proofs

open Silmaril.Milawa.Level3.Proofs

-- The generated proofs share simplifier arguments across each source recipe.
set_option linter.unusedSimpArgs false

/-- The recipe is valid for each substitution with the source arity and
side guards, when its original children have been derived in this context. -/
@[expose] def HasWitness (s : Schema) : Prop :=
  ∀ {ctx : Context}, SourceContext ctx → ∀ env : Env,
    s.checkSupplied ctx env = true →
    (∀ f ∈ s.premises.map (FormulaPattern.eval env), Level1.Derives ctx f) →
    Level1.Derives ctx (s.result.eval env)

private theorem constant_quote {t : Term}
    (h : Guard.isQuoted t = true) :
    ∃ a, t = .quote a := by
  cases t <;> simp_all [Guard.isQuoted]

-- All constant call names in the fixed recipes are among the wrapper arities.
local macro "formula_arity" : tactic =>
  `(tactic| simp [Formula.wellFormed, Term.wellFormed, Arguments.wellFormed,
    Arguments.ofList, Arguments.length, functionName, variableName, *])

private theorem derive_clause_aux_disjoined_update_clause_twiddle {ctx : Context} (ready : SourceContext ctx)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (fQ : Formula) (wfQ : fQ.wellFormed ctx.hasArity = true)
    (fR : Formula) (wfR : fR.wellFormed ctx.hasArity = true)
    (fS : Formula) (wfS : fS.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fR (Formula.por (Formula.por fP fQ) fS)))
    : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.por fS fQ) fR)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 := p0
  have p2 : Level1.Derives ctx (Formula.por fR (Formula.por fP (Formula.por fQ fS))) := by
    exact disjoined_right_associativity p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.por fR fP) (Formula.por fQ fS)) := by
    exact associativity p2 (by formula_arity)
  have p4 : Level1.Derives ctx (Formula.por (Formula.por fR fP) (Formula.por fS fQ)) := by
    exact disjoined_commute_or p3 (by formula_arity)
  have p5 : Level1.Derives ctx (Formula.por (Formula.por fS fQ) (Formula.por fR fP)) := by
    exact commute_or p4 (by formula_arity)
  have p6 : Level1.Derives ctx (Formula.por (Formula.por (Formula.por fS fQ) fR) fP) := by
    exact associativity p5 (by formula_arity)
  have p7 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.por fS fQ) fR)) := by
    exact commute_or p6 (by formula_arity)
  exact p7

private theorem witness_clause_aux_disjoined_update_clause_twiddle : HasWitness
  clause_aux_disjoined_update_clause_twiddle := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "R") (Formula.por (Formula.por (env.formulas "P")
    (env.formulas "Q")) (env.formulas "S"))) :=
    children _ (by simp [clause_aux_disjoined_update_clause_twiddle, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [clause_aux_disjoined_update_clause_twiddle, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  have fQWf : (env.formulas "Q").wellFormed ctx.hasArity = true := by grind
  have fRWf : (env.formulas "R").wellFormed ctx.hasArity = true := by grind
  have fSWf : (env.formulas "S").wellFormed ctx.hasArity = true := by grind
  exact derive_clause_aux_disjoined_update_clause_twiddle ready
    _ fPWf
    _ fQWf
    _ fRWf
    _ fSWf
    input0

private theorem derive_build_reflexivity {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    : Level1.Derives ctx (Formula.pequal tA tA) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p0 : Level1.Derives ctx (Formula.pequal (Term.var "X") (Term.var "X")) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p1 : Level1.Derives ctx (Formula.pequal tA tA) := by
    apply instantiate p0 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  exact p1

private theorem witness_build_reflexivity : HasWitness build_reflexivity := by
  intro ctx ready env supplied children
  clear children
  simp only [build_reflexivity, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_reflexivity ready
    _ tAWf

private theorem derive_build_commute_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal tA tB))
    : Level1.Derives ctx (Formula.pequal tB tA) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.var "Y") (Term.var "X"))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal tB tA)) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal tB tA) := by
    exact modus_ponens p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_commute_pequal : HasWitness build_commute_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (env.terms "A") (env.terms "B")) :=
    children _ (by simp [build_commute_pequal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_commute_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_commute_pequal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_commute_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tB)))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal tB tA)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.var "Y") (Term.var "X"))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal tB tA)) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal tB
    tA))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal tB tA)) := by
    exact disjoined_modus_ponens p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_commute_pequal : HasWitness build_disjoined_commute_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "A") (env.terms "B")))
    :=
    children _ (by simp [build_disjoined_commute_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_commute_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_commute_pequal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_commute_not_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA tB)))
    : Level1.Derives ctx (Formula.pnot (Formula.pequal tB tA)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.var "Y") (Term.var "X"))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "Y") (Term.var "X")) (Formula.pnot
    (Formula.pequal (Term.var "X") (Term.var "Y")))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal tA tB) (Formula.pnot (Formula.pequal tB tA))) := by
    apply instantiate p2 [("X", tB), ("Y", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.pnot (Formula.pequal tB tA)) := by
    exact modus_ponens_2 p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_commute_not_pequal : HasWitness build_commute_not_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (env.terms "A") (env.terms "B"))) :=
    children _ (by simp [build_commute_not_pequal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_commute_not_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_commute_not_pequal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_commute_not_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA tB))))
    : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tB tA))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.var "Y") (Term.var "X"))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "Y") (Term.var "X")) (Formula.pnot
    (Formula.pequal (Term.var "X") (Term.var "Y")))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal tA tB) (Formula.pnot (Formula.pequal tB tA))) := by
    apply instantiate p2 [("X", tB), ("Y", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal tA tB) (Formula.pnot (Formula.pequal tB
    tA)))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tB tA))) := by
    exact disjoined_modus_ponens_2 p5 p4 (by formula_arity)
  exact p6

private theorem witness_build_disjoined_commute_not_pequal : HasWitness build_disjoined_commute_not_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (env.terms "A")
    (env.terms "B")))) :=
    children _ (by simp [build_disjoined_commute_not_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_commute_not_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_commute_not_pequal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_substitute_into_not_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA tB)))
    (p1 : Level1.Derives ctx (Formula.pequal tC tA))
    : Level1.Derives ctx (Formula.pnot (Formula.pequal tC tB)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.var "Y")) (Formula.por
    (Formula.pnot (Formula.pequal (Term.var "Z") (Term.var "X"))) (Formula.pnot (Formula.pequal (Term.var "Z")
    (Term.var "Y"))))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal tA tB) (Formula.por (Formula.pnot (Formula.pequal tC
    tA)) (Formula.pnot (Formula.pequal tC tB)))) := by
    apply instantiate p2 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tC tA)) (Formula.pnot (Formula.pequal tC
    tB))) := by
    exact modus_ponens_2 p4 p3 (by formula_arity)
  have p6 := p1
  have p7 : Level1.Derives ctx (Formula.pnot (Formula.pequal tC tB)) := by
    exact modus_ponens p6 p5 (by formula_arity)
  exact p7

private theorem witness_build_substitute_into_not_pequal : HasWitness build_substitute_into_not_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (env.terms "A") (env.terms "B"))) :=
    children _ (by simp [build_substitute_into_not_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.pequal (env.terms "C") (env.terms "A")) :=
    children _ (by simp [build_substitute_into_not_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_substitute_into_not_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_substitute_into_not_pequal ready
    _ tAWf
    _ tBWf
    _ tCWf
    input0
    input1

private theorem derive_build_disjoined_substitute_into_not_pequal_lemma_1 {ctx : Context} (ready : SourceContext
  ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA tB))))
    : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tC tA)) (Formula.pnot
      (Formula.pequal tC tB)))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.var "Y")) (Formula.por
    (Formula.pnot (Formula.pequal (Term.var "Z") (Term.var "X"))) (Formula.pnot (Formula.pequal (Term.var "Z")
    (Term.var "Y"))))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal tA tB) (Formula.por (Formula.pnot (Formula.pequal tC
    tA)) (Formula.pnot (Formula.pequal tC tB)))) := by
    apply instantiate p1 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal tA tB) (Formula.por (Formula.pnot
    (Formula.pequal tC tA)) (Formula.pnot (Formula.pequal tC tB))))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tC tA)) (Formula.pnot
    (Formula.pequal tC tB)))) := by
    exact disjoined_modus_ponens_2 p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_substitute_into_not_pequal_lemma_1 : HasWitness
  build_disjoined_substitute_into_not_pequal_lemma_1 := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (env.terms "A")
    (env.terms "B")))) :=
    children _ (by simp [build_disjoined_substitute_into_not_pequal_lemma_1, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_substitute_into_not_pequal_lemma_1, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_substitute_into_not_pequal_lemma_1 ready
    _ tAWf
    _ tBWf
    _ tCWf
    _ fPWf
    input0

private theorem derive_build_disjoined_substitute_into_not_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA tB))))
    (p1 : Level1.Derives ctx (Formula.por fP (Formula.pequal tC tA)))
    : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tC tB))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tC tA)) (Formula.pnot
    (Formula.pequal tC tB)))) := by
    exact derive_build_disjoined_substitute_into_not_pequal_lemma_1 ready tA (by formula_arity) tB (by
      formula_arity) tC (by formula_arity) fP (by formula_arity) p0
  have p3 := p1
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tC tB))) := by
    exact disjoined_modus_ponens p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_disjoined_substitute_into_not_pequal : HasWitness
  build_disjoined_substitute_into_not_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (env.terms "A")
    (env.terms "B")))) :=
    children _ (by simp [build_disjoined_substitute_into_not_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "C") (env.terms "A")))
    :=
    children _ (by simp [build_disjoined_substitute_into_not_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_disjoined_substitute_into_not_pequal, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_substitute_into_not_pequal ready
    _ tAWf
    _ tBWf
    _ tCWf
    _ fPWf
    input0
    input1

private theorem derive_build_transitivity_of_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal tA tB))
    (p1 : Level1.Derives ctx (Formula.pequal tB tC))
    : Level1.Derives ctx (Formula.pequal tA tC) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.por (Formula.pnot (Formula.pequal (Term.var "Y") (Term.var "Z"))) (Formula.pequal (Term.var "X")
    (Term.var "Z")))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.por (Formula.pnot
    (Formula.pequal tB tC)) (Formula.pequal tA tC))) := by
    apply instantiate p2 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tB tC)) (Formula.pequal tA tC)) := by
    exact modus_ponens p4 p3 (by formula_arity)
  have p6 := p1
  have p7 : Level1.Derives ctx (Formula.pequal tA tC) := by
    exact modus_ponens p6 p5 (by formula_arity)
  exact p7

private theorem witness_build_transitivity_of_pequal : HasWitness build_transitivity_of_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (env.terms "A") (env.terms "B")) :=
    children _ (by simp [build_transitivity_of_pequal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.pequal (env.terms "B") (env.terms "C")) :=
    children _ (by simp [build_transitivity_of_pequal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_transitivity_of_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_transitivity_of_pequal ready
    _ tAWf
    _ tBWf
    _ tCWf
    input0
    input1

private theorem derive_build_disjoined_transitivity_of_pequal_lemma_1 {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tB)))
    (p1 : Level1.Derives ctx (Formula.por fP (Formula.pequal tB tC)))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tC)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.por (Formula.pnot (Formula.pequal (Term.var "Y") (Term.var "Z"))) (Formula.pequal (Term.var "X")
    (Term.var "Z")))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.por (Formula.pnot
    (Formula.pequal tB tC)) (Formula.pequal tA tC))) := by
    apply instantiate p2 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.por
    (Formula.pnot (Formula.pequal tB tC)) (Formula.pequal tA tC)))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tB tC)) (Formula.pequal tA
    tC))) := by
    exact disjoined_modus_ponens p5 p4 (by formula_arity)
  have p7 := p1
  have p8 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tC)) := by
    exact disjoined_modus_ponens p7 p6 (by formula_arity)
  exact p8

private theorem witness_build_disjoined_transitivity_of_pequal_lemma_1 : HasWitness
  build_disjoined_transitivity_of_pequal_lemma_1 := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "A") (env.terms "B")))
    :=
    children _ (by simp [build_disjoined_transitivity_of_pequal_lemma_1, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "B") (env.terms "C")))
    :=
    children _ (by simp [build_disjoined_transitivity_of_pequal_lemma_1, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_disjoined_transitivity_of_pequal_lemma_1, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_transitivity_of_pequal_lemma_1 ready
    _ tAWf
    _ tBWf
    _ tCWf
    _ fPWf
    input0
    input1

private theorem derive_build_disjoined_transitivity_of_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tB)))
    (p1 : Level1.Derives ctx (Formula.por fP (Formula.pequal tB tC)))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tC)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tC)) := by
    exact derive_build_disjoined_transitivity_of_pequal_lemma_1 ready tA (by formula_arity) tB (by formula_arity) tC
      (by formula_arity) fP (by formula_arity) p0 p1
  exact p2

private theorem witness_build_disjoined_transitivity_of_pequal : HasWitness build_disjoined_transitivity_of_pequal
  := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "A") (env.terms "B")))
    :=
    children _ (by simp [build_disjoined_transitivity_of_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "B") (env.terms "C")))
    :=
    children _ (by simp [build_disjoined_transitivity_of_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_disjoined_transitivity_of_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_transitivity_of_pequal ready
    _ tAWf
    _ tBWf
    _ tCWf
    _ fPWf
    input0
    input1

private theorem derive_build_not_nil_from_t {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal tA (Term.quote Object.truth)))
    : Level1.Derives ctx (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.truth)))
    (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote Object.truth)))
    (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))) := by
    apply instantiate p1 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))) := by
    exact modus_ponens p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_not_nil_from_t : HasWitness build_not_nil_from_t := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (env.terms "A") (Term.quote Object.truth)) :=
    children _ (by simp [build_not_nil_from_t, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_not_nil_from_t, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_not_nil_from_t ready
    _ tAWf
    input0

private theorem derive_build_disjoined_not_nil_from_t {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA (Term.quote Object.truth))))
    : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.truth)))
    (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote Object.truth)))
    (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))) := by
    apply instantiate p1 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote
    Object.truth))) (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))) := by
    exact disjoined_modus_ponens p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_not_nil_from_t : HasWitness build_disjoined_not_nil_from_t := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "A") (Term.quote
    Object.truth))) :=
    children _ (by simp [build_disjoined_not_nil_from_t, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_not_nil_from_t, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_not_nil_from_t ready
    _ tAWf
    _ fPWf
    input0

private theorem derive_build_not_t_from_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal tA (Term.quote Object.nil)))
    : Level1.Derives ctx (Formula.pnot (Formula.pequal tA (Term.quote Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.truth)))
    (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))
    (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.truth)))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))) (Formula.pnot
    (Formula.pequal tA (Term.quote Object.truth)))) := by
    apply instantiate p2 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA (Term.quote Object.truth))) := by
    exact modus_ponens p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_not_t_from_nil : HasWitness build_not_t_from_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (env.terms "A") (Term.quote Object.nil)) :=
    children _ (by simp [build_not_t_from_nil, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_not_t_from_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_not_t_from_nil ready
    _ tAWf
    input0

private theorem derive_build_disjoined_not_t_from_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA (Term.quote Object.nil))))
    : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA (Term.quote Object.truth)))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.truth)))
    (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))
    (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.truth)))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))) (Formula.pnot
    (Formula.pequal tA (Term.quote Object.truth)))) := by
    apply instantiate p2 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote
    Object.nil))) (Formula.pnot (Formula.pequal tA (Term.quote Object.truth))))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA (Term.quote Object.truth)))) := by
    exact disjoined_modus_ponens p5 p4 (by formula_arity)
  exact p6

private theorem witness_build_disjoined_not_t_from_nil : HasWitness build_disjoined_not_t_from_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "A") (Term.quote
    Object.nil))) :=
    children _ (by simp [build_disjoined_not_t_from_nil, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_not_t_from_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_not_t_from_nil ready
    _ tAWf
    _ fPWf
    input0

private theorem derive_build_equal_reflexivity {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tA])) (Term.quote Object.truth))
      := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var
    "X")])) (Term.quote Object.truth)) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p1 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tA])) (Term.quote
    Object.truth)) := by
    apply instantiate p0 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  exact p1

private theorem witness_build_equal_reflexivity : HasWitness build_equal_reflexivity := by
  intro ctx ready env supplied children
  clear children
  simp only [build_equal_reflexivity, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_equal_reflexivity ready
    _ tAWf

private theorem derive_build_equal_t_from_not_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
      (Term.quote Object.nil))))
    : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote Object.truth))
      := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.nil)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth)) := by
    exact modus_ponens_2 p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_equal_t_from_not_nil : HasWitness build_equal_t_from_not_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(env.terms
    "A"), (env.terms "B")])) (Term.quote Object.nil))) :=
    children _ (by simp [build_equal_t_from_not_nil, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_equal_t_from_not_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_equal_t_from_not_nil ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_equal_t_from_not_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA,
      tB])) (Term.quote Object.nil)))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.nil)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tB])) (Term.quote Object.nil)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth)))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens_2 p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_equal_t_from_not_nil : HasWitness build_disjoined_equal_t_from_not_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.nil)))) :=
    children _ (by simp [build_disjoined_equal_t_from_not_nil, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_equal_t_from_not_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_equal_t_from_not_nil ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_equal_nil_from_not_t {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
      (Term.quote Object.truth))))
    : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote Object.nil)) :=
      by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.nil)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var
    "X"), (Term.var "Y")])) (Term.quote Object.nil))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.nil))) := by
    apply instantiate p2 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.nil)) := by
    exact modus_ponens_2 p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_equal_nil_from_not_t : HasWitness build_equal_nil_from_not_t := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(env.terms
    "A"), (env.terms "B")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_equal_nil_from_not_t, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_equal_nil_from_not_t, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_equal_nil_from_not_t ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_equal_nil_from_not_t {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA,
      tB])) (Term.quote Object.truth)))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.nil))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.nil)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var
    "X"), (Term.var "Y")])) (Term.quote Object.nil))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.nil))) := by
    apply instantiate p2 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tB])) (Term.quote Object.truth)) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil)))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil))) := by
    exact disjoined_modus_ponens_2 p5 p4 (by formula_arity)
  exact p6

private theorem witness_build_disjoined_equal_nil_from_not_t : HasWitness build_disjoined_equal_nil_from_not_t := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.truth)))) :=
    children _ (by simp [build_disjoined_equal_nil_from_not_t, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_equal_nil_from_not_t, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_equal_nil_from_not_t ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_pequal_from_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth)))
    : Level1.Derives ctx (Formula.pequal tA tB) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.var "Y")) (Formula.pequal
    (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.nil))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.nil)) (Formula.pequal (Term.var "X") (Term.var "Y"))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil)) (Formula.pequal tA tB)) := by
    apply instantiate p2 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil))) := by
    exact derive_build_not_nil_from_t ready (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (by formula_arity) p4
  have p6 : Level1.Derives ctx (Formula.pequal tA tB) := by
    exact modus_ponens_2 p5 p3 (by formula_arity)
  exact p6

private theorem witness_build_pequal_from_equal : HasWitness build_pequal_from_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(env.terms "A"), (env.terms
    "B")])) (Term.quote Object.truth)) :=
    children _ (by simp [build_pequal_from_equal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_pequal_from_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_pequal_from_equal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_pequal_from_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
      (Term.quote Object.truth))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tB)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.var "Y")) (Formula.pequal
    (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.nil))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.nil)) (Formula.pequal (Term.var "X") (Term.var "Y"))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil)) (Formula.pequal tA tB)) := by
    apply instantiate p2 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tB])) (Term.quote Object.nil)) (Formula.pequal tA tB))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tB])) (Term.quote Object.nil)))) := by
    exact derive_build_disjoined_not_nil_from_t ready (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (by
      formula_arity) fP (by formula_arity) p5
  have p7 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tB)) := by
    exact disjoined_modus_ponens_2 p6 p4 (by formula_arity)
  exact p7

private theorem witness_build_disjoined_pequal_from_equal : HasWitness build_disjoined_pequal_from_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_disjoined_pequal_from_equal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_pequal_from_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_pequal_from_equal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_not_equal_from_not_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA tB)))
    : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote Object.nil)) :=
      by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.var "Y")) (Formula.pequal
    (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.nil))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal tA tB) (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tA, tB])) (Term.quote Object.nil))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.nil)) := by
    exact modus_ponens_2 p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_not_equal_from_not_pequal : HasWitness build_not_equal_from_not_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (env.terms "A") (env.terms "B"))) :=
    children _ (by simp [build_not_equal_from_not_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_not_equal_from_not_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_not_equal_from_not_pequal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_not_equal_from_not_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA tB))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.nil))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.var "Y")) (Formula.pequal
    (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.nil))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal tA tB) (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tA, tB])) (Term.quote Object.nil))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal tA tB) (Formula.pequal (Term.call
    "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote Object.nil)))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil))) := by
    exact disjoined_modus_ponens_2 p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_not_equal_from_not_pequal : HasWitness
  build_disjoined_not_equal_from_not_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (env.terms "A")
    (env.terms "B")))) :=
    children _ (by simp [build_disjoined_not_equal_from_not_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_not_equal_from_not_pequal, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_not_equal_from_not_pequal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_commute_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth)))
    : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tA])) (Term.quote Object.truth))
      := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var
    "Y")])) (Term.call "EQUAL" (Arguments.ofList [(Term.var "Y"), (Term.var "X")]))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tA])) (Term.call "EQUAL"
    (Arguments.ofList [tA, tB]))) := by
    apply instantiate p1 [("X", tB), ("Y", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tA])) (Term.quote
    Object.truth)) := by
    exact derive_build_transitivity_of_pequal ready (Term.call "EQUAL" (Arguments.ofList [tB, tA])) (by
      formula_arity) (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (by formula_arity) (Term.quote Object.truth)
      (by formula_arity) p2 p3
  exact p4

private theorem witness_build_commute_equal : HasWitness build_commute_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(env.terms "A"), (env.terms
    "B")])) (Term.quote Object.truth)) :=
    children _ (by simp [build_commute_equal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_commute_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_commute_equal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_commute_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
      (Term.quote Object.truth))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tA])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var
    "Y")])) (Term.call "EQUAL" (Arguments.ofList [(Term.var "Y"), (Term.var "X")]))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tA])) (Term.call "EQUAL"
    (Arguments.ofList [tA, tB]))) := by
    apply instantiate p1 [("X", tB), ("Y", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tA]))
    (Term.call "EQUAL" (Arguments.ofList [tA, tB])))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tA]))
    (Term.quote Object.truth))) := by
    exact derive_build_disjoined_transitivity_of_pequal ready (Term.call "EQUAL" (Arguments.ofList [tB, tA])) (by
      formula_arity) (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (by formula_arity) (Term.quote Object.truth)
      (by formula_arity) fP (by formula_arity) p3 p4
  exact p5

private theorem witness_build_disjoined_commute_equal : HasWitness build_disjoined_commute_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_disjoined_commute_equal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_commute_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_commute_equal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_equal_from_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal tA tB))
    : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote Object.truth))
      := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote
    Object.truth))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tA, tB])) (Term.quote Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth)) := by
    exact modus_ponens p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_equal_from_pequal : HasWitness build_equal_from_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (env.terms "A") (env.terms "B")) :=
    children _ (by simp [build_equal_from_pequal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_equal_from_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_equal_from_pequal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_equal_from_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tB)))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote
    Object.truth))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tA, tB])) (Term.quote Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal
    (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote Object.truth)))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_equal_from_pequal : HasWitness build_disjoined_equal_from_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "A") (env.terms "B")))
    :=
    children _ (by simp [build_disjoined_equal_from_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_equal_from_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_equal_from_pequal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_not_pequal_from_not_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.nil)))
    : Level1.Derives ctx (Formula.pnot (Formula.pequal tA tB)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote
    Object.truth))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth)) (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))) :=
    by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth)) (Formula.pnot (Formula.pequal tA tB))) := by
    apply instantiate p2 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth))) := by
    exact derive_build_not_t_from_nil ready (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (by formula_arity) p4
  have p6 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA tB)) := by
    exact modus_ponens_2 p5 p3 (by formula_arity)
  exact p6

private theorem witness_build_not_pequal_from_not_equal : HasWitness build_not_pequal_from_not_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(env.terms "A"), (env.terms
    "B")])) (Term.quote Object.nil)) :=
    children _ (by simp [build_not_pequal_from_not_equal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_not_pequal_from_not_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_not_pequal_from_not_equal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_not_pequal_from_not_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
      (Term.quote Object.nil))))
    : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA tB))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote
    Object.truth))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth)) (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))) :=
    by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth)) (Formula.pnot (Formula.pequal tA tB))) := by
    apply instantiate p2 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tB])) (Term.quote Object.truth)) (Formula.pnot (Formula.pequal tA tB)))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tB])) (Term.quote Object.truth)))) := by
    exact derive_build_disjoined_not_t_from_nil ready (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (by
      formula_arity) fP (by formula_arity) p5
  have p7 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA tB))) := by
    exact disjoined_modus_ponens_2 p6 p4 (by formula_arity)
  exact p7

private theorem witness_build_disjoined_not_pequal_from_not_equal : HasWitness
  build_disjoined_not_pequal_from_not_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.nil))) :=
    children _ (by simp [build_disjoined_not_pequal_from_not_equal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_not_pequal_from_not_equal, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_not_pequal_from_not_equal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_transitivity_of_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth)))
    (p1 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tC])) (Term.quote
      Object.truth)))
    : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tC])) (Term.quote Object.truth))
      := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal
    (Term.call "EQUAL" (Arguments.ofList [(Term.var "Y"), (Term.var "Z")])) (Term.quote Object.truth)))
    (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Z")])) (Term.quote
    Object.truth)))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA,
    tB])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tB, tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tC])) (Term.quote Object.truth)))) := by
    apply instantiate p2 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB,
    tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tC])) (Term.quote
    Object.truth))) := by
    exact modus_ponens p4 p3 (by formula_arity)
  have p6 := p1
  have p7 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tC])) (Term.quote
    Object.truth)) := by
    exact modus_ponens p6 p5 (by formula_arity)
  exact p7

private theorem witness_build_transitivity_of_equal : HasWitness build_transitivity_of_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(env.terms "A"), (env.terms
    "B")])) (Term.quote Object.truth)) :=
    children _ (by simp [build_transitivity_of_equal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(env.terms "B"), (env.terms
    "C")])) (Term.quote Object.truth)) :=
    children _ (by simp [build_transitivity_of_equal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_transitivity_of_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_transitivity_of_equal ready
    _ tAWf
    _ tBWf
    _ tCWf
    input0
    input1

private theorem derive_build_disjoined_transitivity_of_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
      (Term.quote Object.truth))))
    (p1 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tB, tC]))
      (Term.quote Object.truth))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tC])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal
    (Term.call "EQUAL" (Arguments.ofList [(Term.var "Y"), (Term.var "Z")])) (Term.quote Object.truth)))
    (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.var "X"), (Term.var "Z")])) (Term.quote
    Object.truth)))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA,
    tB])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tB, tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tC])) (Term.quote Object.truth)))) := by
    apply instantiate p2 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tA, tB])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal (Term.call
    "EQUAL" (Arguments.ofList [tB, tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tA, tC])) (Term.quote Object.truth))))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tB, tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [tA, tC])) (Term.quote Object.truth)))) := by
    exact disjoined_modus_ponens p5 p4 (by formula_arity)
  have p7 := p1
  have p8 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tC]))
    (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens p7 p6 (by formula_arity)
  exact p8

private theorem witness_build_disjoined_transitivity_of_equal : HasWitness build_disjoined_transitivity_of_equal :=
  by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_disjoined_transitivity_of_equal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [(env.terms "B"), (env.terms "C")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_disjoined_transitivity_of_equal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_disjoined_transitivity_of_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_transitivity_of_equal ready
    _ tAWf
    _ tBWf
    _ tCWf
    _ fPWf
    input0
    input1

private theorem derive_build_not_pequal_constants {ctx : Context} (ready : SourceContext ctx)
    (tC1 : Term) (wfC1 : tC1.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC2 : Term) (wfC2 : tC2.wellFormed ctx.hasArity (fun _ => true) = true)
    (const1 : Guard.isQuoted tC1 = true)
    (const2 : Guard.isQuoted tC2 = true)
    (different : tC1 ≠ tC2)
    : Level1.Derives ctx (Formula.pnot (Formula.pequal tC1 tC2)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  obtain ⟨object1, rfl⟩ := constant_quote const1
  obtain ⟨object2, rfl⟩ := constant_quote const2
  have p0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(Term.quote object1),
    (Term.quote object2)])) (Term.quote Object.nil)) := by
    exact equal_distinct_quotes ready object1 object2 (fun eq => different (congrArg Term.quote eq))
  have p1 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.quote object1) (Term.quote object2))) := by
    exact derive_build_not_pequal_from_not_equal ready (Term.quote object1) (by formula_arity) (Term.quote object2)
      (by formula_arity) p0
  exact p1

private theorem witness_build_not_pequal_constants : HasWitness build_not_pequal_constants := by
  intro ctx ready env supplied children
  clear children
  simp only [build_not_pequal_constants, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and, Guard.check,
      decide_eq_true_eq] at supplied
  have tC1Wf : (env.terms "C1").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tC2Wf : (env.terms "C2").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_not_pequal_constants ready
    _ tC1Wf
    _ tC2Wf
    supplied.2.1 supplied.2.2.1 (of_decide_eq_true supplied.2.2.2)

private theorem derive_build_if_when_not_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))))
    : Level1.Derives ctx (Formula.pequal (Term.call "IF" (Arguments.ofList [tA, tB, tC])) tB) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.quote Object.nil)) (Formula.pequal
    (Term.call "IF" (Arguments.ofList [(Term.var "X"), (Term.var "Y"), (Term.var "Z")])) (Term.var "Y"))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal tA (Term.quote Object.nil)) (Formula.pequal (Term.call
    "IF" (Arguments.ofList [tA, tB, tC])) tB)) := by
    apply instantiate p1 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "IF" (Arguments.ofList [tA, tB, tC])) tB) := by
    exact modus_ponens_2 p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_if_when_not_nil : HasWitness build_if_when_not_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (env.terms "A") (Term.quote Object.nil))) :=
    children _ (by simp [build_if_when_not_nil, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_if_when_not_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_if_when_not_nil ready
    _ tAWf
    _ tBWf
    _ tCWf
    input0

private theorem derive_build_if_when_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal tA (Term.quote Object.nil)))
    : Level1.Derives ctx (Formula.pequal (Term.call "IF" (Arguments.ofList [tA, tB, tC])) tC) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))
    (Formula.pequal (Term.call "IF" (Arguments.ofList [(Term.var "X"), (Term.var "Y"), (Term.var "Z")])) (Term.var
    "Z"))) := by
    exact axiom_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))
    (Formula.pequal (Term.call "IF" (Arguments.ofList [tA, tB, tC])) tC)) := by
    apply instantiate p1 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "IF" (Arguments.ofList [tA, tB, tC])) tC) := by
    exact modus_ponens p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_if_when_nil : HasWitness build_if_when_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (env.terms "A") (Term.quote Object.nil)) :=
    children _ (by simp [build_if_when_nil, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_if_when_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_if_when_nil ready
    _ tAWf
    _ tBWf
    _ tCWf
    input0

private theorem derive_build_iff_t_from_not_pequal_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))))
    : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote Object.truth)]))
      (Term.quote Object.truth)) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.quote Object.nil)) (Formula.pequal
    (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.quote Object.truth)])) (Term.quote Object.truth))) :=
    by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal tA (Term.quote Object.nil)) (Formula.pequal (Term.call
    "IFF" (Arguments.ofList [tA, (Term.quote Object.truth)])) (Term.quote Object.truth))) := by
    apply instantiate p1 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote Object.truth)]))
    (Term.quote Object.truth)) := by
    exact modus_ponens_2 p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_iff_t_from_not_pequal_nil : HasWitness build_iff_t_from_not_pequal_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (env.terms "A") (Term.quote Object.nil))) :=
    children _ (by simp [build_iff_t_from_not_pequal_nil, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_iff_t_from_not_pequal_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_iff_t_from_not_pequal_nil ready
    _ tAWf
    input0

private theorem derive_build_disjoined_iff_t_from_not_pequal_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote
      Object.truth)])) (Term.quote Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.quote Object.nil)) (Formula.pequal
    (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.quote Object.truth)])) (Term.quote Object.truth))) :=
    by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal tA (Term.quote Object.nil)) (Formula.pequal (Term.call
    "IFF" (Arguments.ofList [tA, (Term.quote Object.truth)])) (Term.quote Object.truth))) := by
    apply instantiate p1 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal tA (Term.quote Object.nil))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote Object.truth)])) (Term.quote
    Object.truth)))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote
    Object.truth)])) (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens_2 p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_iff_t_from_not_pequal_nil : HasWitness
  build_disjoined_iff_t_from_not_pequal_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (env.terms "A")
    (Term.quote Object.nil)))) :=
    children _ (by simp [build_disjoined_iff_t_from_not_pequal_nil, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_iff_t_from_not_pequal_nil, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_iff_t_from_not_pequal_nil ready
    _ tAWf
    _ fPWf
    input0

private theorem derive_build_not_pequal_nil_from_iff_t {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote
      Object.truth)])) (Term.quote Object.nil))))
    : Level1.Derives ctx (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.quote Object.truth)])) (Term.quote
    Object.nil))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote Object.truth)])) (Term.quote Object.nil)))
    := by
    apply instantiate p1 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote
    Object.truth)])) (Term.quote Object.nil)) (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))) := by
    exact commute_or p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))) := by
    exact modus_ponens_2 p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_not_pequal_nil_from_iff_t : HasWitness build_not_pequal_nil_from_iff_t := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [(env.terms
    "A"), (Term.quote Object.truth)])) (Term.quote Object.nil))) :=
    children _ (by simp [build_not_pequal_nil_from_iff_t, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_not_pequal_nil_from_iff_t, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_not_pequal_nil_from_iff_t ready
    _ tAWf
    input0

private theorem derive_build_disjoined_not_pequal_nil_from_iff_t {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
      (Term.quote Object.truth)])) (Term.quote Object.nil)))))
    : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.quote Object.truth)])) (Term.quote
    Object.nil))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote Object.truth)])) (Term.quote Object.nil)))
    := by
    apply instantiate p1 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote
    Object.truth)])) (Term.quote Object.nil)) (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))) := by
    exact commute_or p2 (by formula_arity)
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
    (Term.quote Object.truth)])) (Term.quote Object.nil)) (Formula.pnot (Formula.pequal tA (Term.quote
    Object.nil))))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal tA (Term.quote Object.nil)))) := by
    exact disjoined_modus_ponens_2 p5 p4 (by formula_arity)
  exact p6

private theorem witness_build_disjoined_not_pequal_nil_from_iff_t : HasWitness
  build_disjoined_not_pequal_nil_from_iff_t := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [(env.terms "A"), (Term.quote Object.truth)])) (Term.quote Object.nil)))) :=
    children _ (by simp [build_disjoined_not_pequal_nil_from_iff_t, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_not_pequal_nil_from_iff_t, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_not_pequal_nil_from_iff_t ready
    _ tAWf
    _ fPWf
    input0

private theorem derive_build_iff_t_from_not_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
      Object.nil))))
    : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote Object.truth)) :=
      by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.nil)) (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil)) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth)) := by
    exact modus_ponens_2 p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_iff_t_from_not_nil : HasWitness build_iff_t_from_not_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [(env.terms
    "A"), (env.terms "B")])) (Term.quote Object.nil))) :=
    children _ (by simp [build_iff_t_from_not_nil, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_iff_t_from_not_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_iff_t_from_not_nil ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_iff_t_from_not_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
      tB])) (Term.quote Object.nil)))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.nil)) (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"),
    (Term.var "Y")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB]))
    (Term.quote Object.nil)) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
    tB])) (Term.quote Object.nil)) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth)))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens_2 p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_iff_t_from_not_nil : HasWitness build_disjoined_iff_t_from_not_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.nil)))) :=
    children _ (by simp [build_disjoined_iff_t_from_not_nil, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_iff_t_from_not_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_iff_t_from_not_nil ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_iff_reflexivity {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tA])) (Term.quote Object.truth)) :=
      by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p0 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.var "X")]))
    (Term.quote Object.truth)) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p1 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tA])) (Term.quote
    Object.truth)) := by
    apply instantiate p0 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  exact p1

private theorem witness_build_iff_reflexivity : HasWitness build_iff_reflexivity := by
  intro ctx ready env supplied children
  clear children
  simp only [build_iff_reflexivity, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_iff_reflexivity ready
    _ tAWf

private theorem derive_build_commute_iff {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth)))
    : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tA])) (Term.quote Object.truth)) :=
      by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.var "Y")]))
    (Term.call "IFF" (Arguments.ofList [(Term.var "Y"), (Term.var "X")]))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tA])) (Term.call "IFF"
    (Arguments.ofList [tA, tB]))) := by
    apply instantiate p1 [("X", tB), ("Y", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tA])) (Term.quote
    Object.truth)) := by
    exact derive_build_transitivity_of_pequal ready (Term.call "IFF" (Arguments.ofList [tB, tA])) (by formula_arity)
      (Term.call "IFF" (Arguments.ofList [tA, tB])) (by formula_arity) (Term.quote Object.truth) (by formula_arity)
      p2 p3
  exact p4

private theorem witness_build_commute_iff : HasWitness build_commute_iff := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [(env.terms "A"), (env.terms
    "B")])) (Term.quote Object.truth)) :=
    children _ (by simp [build_commute_iff, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_commute_iff, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_commute_iff ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_commute_iff {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB]))
      (Term.quote Object.truth))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tA])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.var "Y")]))
    (Term.call "IFF" (Arguments.ofList [(Term.var "Y"), (Term.var "X")]))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tA])) (Term.call "IFF"
    (Arguments.ofList [tA, tB]))) := by
    apply instantiate p1 [("X", tB), ("Y", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tA]))
    (Term.call "IFF" (Arguments.ofList [tA, tB])))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tA]))
    (Term.quote Object.truth))) := by
    exact derive_build_disjoined_transitivity_of_pequal ready (Term.call "IFF" (Arguments.ofList [tB, tA])) (by
      formula_arity) (Term.call "IFF" (Arguments.ofList [tA, tB])) (by formula_arity) (Term.quote Object.truth) (by
      formula_arity) fP (by formula_arity) p3 p4
  exact p5

private theorem witness_build_disjoined_commute_iff : HasWitness build_disjoined_commute_iff := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_disjoined_commute_iff, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_commute_iff, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_commute_iff ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_transitivity_of_iff {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth)))
    (p1 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tC])) (Term.quote
      Object.truth)))
    : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tC])) (Term.quote Object.truth)) :=
      by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList
    [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal
    (Term.call "IFF" (Arguments.ofList [(Term.var "Y"), (Term.var "Z")])) (Term.quote Object.truth)))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.var "Z")])) (Term.quote
    Object.truth)))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
    tB])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList
    [tB, tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tC])) (Term.quote
    Object.truth)))) := by
    apply instantiate p2 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB,
    tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tC])) (Term.quote
    Object.truth))) := by
    exact modus_ponens p4 p3 (by formula_arity)
  have p6 := p1
  have p7 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tC])) (Term.quote
    Object.truth)) := by
    exact modus_ponens p6 p5 (by formula_arity)
  exact p7

private theorem witness_build_transitivity_of_iff : HasWitness build_transitivity_of_iff := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [(env.terms "A"), (env.terms
    "B")])) (Term.quote Object.truth)) :=
    children _ (by simp [build_transitivity_of_iff, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [(env.terms "B"), (env.terms
    "C")])) (Term.quote Object.truth)) :=
    children _ (by simp [build_transitivity_of_iff, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_transitivity_of_iff, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_transitivity_of_iff ready
    _ tAWf
    _ tBWf
    _ tCWf
    input0
    input1

private theorem derive_build_disjoined_transitivity_of_iff {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (tC : Term) (wfC : tC.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB]))
      (Term.quote Object.truth))))
    (p1 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tB, tC]))
      (Term.quote Object.truth))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tC])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList
    [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal
    (Term.call "IFF" (Arguments.ofList [(Term.var "Y"), (Term.var "Z")])) (Term.quote Object.truth)))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.var "Z")])) (Term.quote
    Object.truth)))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
    tB])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF" (Arguments.ofList
    [tB, tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tC])) (Term.quote
    Object.truth)))) := by
    apply instantiate p2 [("X", tA), ("Y", tB), ("Z", tC)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [tA, tB])) (Term.quote Object.truth))) (Formula.por (Formula.pnot (Formula.pequal (Term.call
    "IFF" (Arguments.ofList [tB, tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [tA, tC])) (Term.quote Object.truth))))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [tB, tC])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
    tC])) (Term.quote Object.truth)))) := by
    exact disjoined_modus_ponens p5 p4 (by formula_arity)
  have p7 := p1
  have p8 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tC]))
    (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens p7 p6 (by formula_arity)
  exact p8

private theorem witness_build_disjoined_transitivity_of_iff : HasWitness build_disjoined_transitivity_of_iff := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_disjoined_transitivity_of_iff, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  have input1 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [(env.terms "B"), (env.terms "C")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_disjoined_transitivity_of_iff, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf1 := Level1.derives_wellFormed input1
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf1
  simp only [build_disjoined_transitivity_of_iff, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tCWf : (env.terms "C").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_transitivity_of_iff ready
    _ tAWf
    _ tBWf
    _ tCWf
    _ fPWf
    input0
    input1

private theorem derive_build_iff_from_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal tA tB))
    : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote Object.truth)) :=
      by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote
    Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [tA, tB])) (Term.quote Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth)) := by
    exact modus_ponens p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_iff_from_pequal : HasWitness build_iff_from_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (env.terms "A") (env.terms "B")) :=
    children _ (by simp [build_iff_from_pequal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_iff_from_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_iff_from_pequal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_iff_from_pequal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA tB)))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.var "Y")))
    (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote
    Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [tA, tB])) (Term.quote Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tA tB)) (Formula.pequal
    (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote Object.truth)))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_iff_from_pequal : HasWitness build_disjoined_iff_from_pequal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "A") (env.terms "B")))
    :=
    children _ (by simp [build_disjoined_iff_from_pequal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_iff_from_pequal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_iff_from_pequal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_iff_from_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (p0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth)))
    : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote Object.truth)) :=
      by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA,
    tB])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 := p0
  have p4 : Level1.Derives ctx (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth)) := by
    exact modus_ponens p3 p2 (by formula_arity)
  exact p4

private theorem witness_build_iff_from_equal : HasWitness build_iff_from_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [(env.terms "A"), (env.terms
    "B")])) (Term.quote Object.truth)) :=
    children _ (by simp [build_iff_from_equal, FormulaPattern.eval, TermPattern.eval, TermPattern.evalArgs,
      Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_iff_from_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  exact derive_build_iff_from_equal ready
    _ tAWf
    _ tBWf
    input0

private theorem derive_build_disjoined_iff_from_equal {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (tB : Term) (wfB : tB.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA, tB]))
      (Term.quote Object.truth))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
      Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList
    [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF"
    (Arguments.ofList [(Term.var "X"), (Term.var "Y")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL" (Arguments.ofList [tA,
    tB])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB])) (Term.quote
    Object.truth))) := by
    apply instantiate p1 [("X", tA), ("Y", tB)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      rcases mem with rfl | rfl <;> formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [tA, tB])) (Term.quote Object.truth))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
    tB])) (Term.quote Object.truth)))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, tB]))
    (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_iff_from_equal : HasWitness build_disjoined_iff_from_equal := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "EQUAL"
    (Arguments.ofList [(env.terms "A"), (env.terms "B")])) (Term.quote Object.truth))) :=
    children _ (by simp [build_disjoined_iff_from_equal, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_iff_from_equal, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have tBWf : (env.terms "B").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_iff_from_equal ready
    _ tAWf
    _ tBWf
    _ fPWf
    input0

private theorem derive_build_disjoined_negative_lit_from_pequal_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA (Term.quote Object.nil))))
    : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "NOT" (Arguments.ofList [tA]))
      (Term.quote Object.nil)))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))
    (Formula.pequal (Term.call "NOT" (Arguments.ofList [(Term.var "X")])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil)))
    (Formula.pnot (Formula.pequal (Term.call "NOT" (Arguments.ofList [(Term.var "X")])) (Term.quote Object.nil))))
    := by
    exact derive_build_disjoined_not_nil_from_t ready (Term.call "NOT" (Arguments.ofList [(Term.var "X")])) (by
      formula_arity) (Formula.pnot (Formula.pequal (Term.var "X") (Term.quote Object.nil))) (by formula_arity) p1
  have p3 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote Object.nil))) (Formula.pnot
    (Formula.pequal (Term.call "NOT" (Arguments.ofList [tA])) (Term.quote Object.nil)))) := by
    apply instantiate p2 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal tA (Term.quote
    Object.nil))) (Formula.pnot (Formula.pequal (Term.call "NOT" (Arguments.ofList [tA])) (Term.quote
    Object.nil))))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "NOT" (Arguments.ofList
    [tA])) (Term.quote Object.nil)))) := by
    exact disjoined_modus_ponens p5 p4 (by formula_arity)
  exact p6

private theorem witness_build_disjoined_negative_lit_from_pequal_nil : HasWitness
  build_disjoined_negative_lit_from_pequal_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (env.terms "A") (Term.quote
    Object.nil))) :=
    children _ (by simp [build_disjoined_negative_lit_from_pequal_nil, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_negative_lit_from_pequal_nil, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_negative_lit_from_pequal_nil ready
    _ tAWf
    _ fPWf
    input0

private theorem derive_build_disjoined_pequal_nil_from_negative_lit {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pnot (Formula.pequal (Term.call "NOT" (Arguments.ofList [tA]))
      (Term.quote Object.nil)))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal tA (Term.quote Object.nil))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.var "X") (Term.quote Object.nil)) (Formula.pequal
    (Term.call "NOT" (Arguments.ofList [(Term.var "X")])) (Term.quote Object.nil))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "NOT" (Arguments.ofList [(Term.var "X")]))
    (Term.quote Object.nil)) (Formula.pequal (Term.var "X") (Term.quote Object.nil))) := by
    exact commute_or p1 (by formula_arity)
  have p3 : Level1.Derives ctx (Formula.por (Formula.pequal (Term.call "NOT" (Arguments.ofList [tA])) (Term.quote
    Object.nil)) (Formula.pequal tA (Term.quote Object.nil))) := by
    apply instantiate p2 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p4 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pequal (Term.call "NOT" (Arguments.ofList
    [tA])) (Term.quote Object.nil)) (Formula.pequal tA (Term.quote Object.nil)))) := by
    exact expansion p3 (by formula_arity)
  have p5 := p0
  have p6 : Level1.Derives ctx (Formula.por fP (Formula.pequal tA (Term.quote Object.nil))) := by
    exact disjoined_modus_ponens_2 p5 p4 (by formula_arity)
  exact p6

private theorem witness_build_disjoined_pequal_nil_from_negative_lit : HasWitness
  build_disjoined_pequal_nil_from_negative_lit := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pnot (Formula.pequal (Term.call "NOT"
    (Arguments.ofList [(env.terms "A")])) (Term.quote Object.nil)))) :=
    children _ (by simp [build_disjoined_pequal_nil_from_negative_lit, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_pequal_nil_from_negative_lit, Schema.checkSupplied, TermPattern.eval,
    TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_pequal_nil_from_negative_lit ready
    _ tAWf
    _ fPWf
    input0

private theorem derive_build_disjoined_iff_when_not_nil {ctx : Context} (ready : SourceContext ctx)
    (tA : Term) (wfA : tA.wellFormed ctx.hasArity (fun _ => true) = true)
    (fP : Formula) (wfP : fP.wellFormed ctx.hasArity = true)
    (p0 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "NOT" (Arguments.ofList [tA])) (Term.quote
      Object.nil))))
    : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote
      Object.truth)])) (Term.quote Object.truth))) := by
  have arityNOT := arity_of_context ready "NOT" 1 (by decide)
  have arityEQUAL := arity_of_context ready "EQUAL" 2 (by decide)
  have arityIFF := arity_of_context ready "IFF" 2 (by decide)
  have arityIF := arity_of_context ready "IF" 3 (by decide)
  have p1 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "NOT" (Arguments.ofList
    [(Term.var "X")])) (Term.quote Object.nil))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [(Term.var "X"),
    (Term.quote Object.truth)])) (Term.quote Object.truth))) := by
    exact theorem_leaf ready _ (by decide) (by formula_arity)
  have p2 : Level1.Derives ctx (Formula.por (Formula.pnot (Formula.pequal (Term.call "NOT" (Arguments.ofList [tA]))
    (Term.quote Object.nil))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote Object.truth)]))
    (Term.quote Object.truth))) := by
    apply instantiate p1 [("X", tA)]
    · simp [Formula.substitute, Term.substitute, Arguments.substitute, Arguments.ofList, List.lookup_cons]
    · apply substitution_of_arity (ctx := ctx)
      intro pair mem
      simp at mem
      subst pair
      formula_arity
    · formula_arity
  have p3 : Level1.Derives ctx (Formula.por fP (Formula.por (Formula.pnot (Formula.pequal (Term.call "NOT"
    (Arguments.ofList [tA])) (Term.quote Object.nil))) (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA,
    (Term.quote Object.truth)])) (Term.quote Object.truth)))) := by
    exact expansion p2 (by formula_arity)
  have p4 := p0
  have p5 : Level1.Derives ctx (Formula.por fP (Formula.pequal (Term.call "IFF" (Arguments.ofList [tA, (Term.quote
    Object.truth)])) (Term.quote Object.truth))) := by
    exact disjoined_modus_ponens p4 p3 (by formula_arity)
  exact p5

private theorem witness_build_disjoined_iff_when_not_nil : HasWitness build_disjoined_iff_when_not_nil := by
  intro ctx ready env supplied children
  have input0 : Level1.Derives ctx (Formula.por (env.formulas "P") (Formula.pequal (Term.call "NOT"
    (Arguments.ofList [(env.terms "A")])) (Term.quote Object.nil))) :=
    children _ (by simp [build_disjoined_iff_when_not_nil, FormulaPattern.eval, TermPattern.eval,
      TermPattern.evalArgs, Arguments.ofList, Object.nil, Object.truth])
  have wf0 := Level1.derives_wellFormed input0
  simp only [Formula.wellFormed, Term.wellFormed, Arguments.ofList, Arguments.wellFormed,
    Bool.and_eq_true] at wf0
  simp only [build_disjoined_iff_when_not_nil, Schema.checkSupplied, TermPattern.eval, TermPattern.evalArgs,
    FormulaPattern.eval, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, true_and] at supplied
  have tAWf : (env.terms "A").wellFormed ctx.hasArity (fun _ => true) = true := by grind
  have fPWf : (env.formulas "P").wellFormed ctx.hasArity = true := by grind
  exact derive_build_disjoined_iff_when_not_nil ready
    _ tAWf
    _ fPWf
    input0

theorem schema_has_witness {s : Schema} (mem : s ∈ schemas) : HasWitness s := by
  simp only [schemas, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact witness_clause_aux_disjoined_update_clause_twiddle
  · exact witness_build_reflexivity
  · exact witness_build_commute_pequal
  · exact witness_build_disjoined_commute_pequal
  · exact witness_build_commute_not_pequal
  · exact witness_build_disjoined_commute_not_pequal
  · exact witness_build_substitute_into_not_pequal
  · exact witness_build_disjoined_substitute_into_not_pequal_lemma_1
  · exact witness_build_disjoined_substitute_into_not_pequal
  · exact witness_build_transitivity_of_pequal
  · exact witness_build_disjoined_transitivity_of_pequal_lemma_1
  · exact witness_build_disjoined_transitivity_of_pequal
  · exact witness_build_not_nil_from_t
  · exact witness_build_disjoined_not_nil_from_t
  · exact witness_build_not_t_from_nil
  · exact witness_build_disjoined_not_t_from_nil
  · exact witness_build_equal_reflexivity
  · exact witness_build_equal_t_from_not_nil
  · exact witness_build_disjoined_equal_t_from_not_nil
  · exact witness_build_equal_nil_from_not_t
  · exact witness_build_disjoined_equal_nil_from_not_t
  · exact witness_build_pequal_from_equal
  · exact witness_build_disjoined_pequal_from_equal
  · exact witness_build_not_equal_from_not_pequal
  · exact witness_build_disjoined_not_equal_from_not_pequal
  · exact witness_build_commute_equal
  · exact witness_build_disjoined_commute_equal
  · exact witness_build_equal_from_pequal
  · exact witness_build_disjoined_equal_from_pequal
  · exact witness_build_not_pequal_from_not_equal
  · exact witness_build_disjoined_not_pequal_from_not_equal
  · exact witness_build_transitivity_of_equal
  · exact witness_build_disjoined_transitivity_of_equal
  · exact witness_build_not_pequal_constants
  · exact witness_build_if_when_not_nil
  · exact witness_build_if_when_nil
  · exact witness_build_iff_t_from_not_pequal_nil
  · exact witness_build_disjoined_iff_t_from_not_pequal_nil
  · exact witness_build_not_pequal_nil_from_iff_t
  · exact witness_build_disjoined_not_pequal_nil_from_iff_t
  · exact witness_build_iff_t_from_not_nil
  · exact witness_build_disjoined_iff_t_from_not_nil
  · exact witness_build_iff_reflexivity
  · exact witness_build_commute_iff
  · exact witness_build_disjoined_commute_iff
  · exact witness_build_transitivity_of_iff
  · exact witness_build_disjoined_transitivity_of_iff
  · exact witness_build_iff_from_pequal
  · exact witness_build_disjoined_iff_from_pequal
  · exact witness_build_iff_from_equal
  · exact witness_build_disjoined_iff_from_equal
  · exact witness_build_disjoined_negative_lit_from_pequal_nil
  · exact witness_build_disjoined_pequal_nil_from_negative_lit
  · exact witness_build_disjoined_iff_when_not_nil

end Silmaril.Milawa.Level3.Fixed.Proofs
