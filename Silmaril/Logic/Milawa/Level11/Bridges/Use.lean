module

public import Silmaril.Logic.Milawa.Level11.Bridges.Formula

/-! The source USE literal removal with checked Level 1 appeals. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Bridge

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context}

def compileFormulaProofs (env : UseEnv ctx) (f : Formula)
    (wf : f.wellFormed ctx.hasArity = true) : CompiledFormula ctx ⟨f, wf⟩ :=
  compileFormulaWith env.formulaEnv f wf

/-- The source USE bridge removes its exact prepended literal using the appeal in extras. -/
def dischargeUse (env : UseEnv ctx) {f goal : ArityFormula ctx} (extras : Proof f)
    (current : CheckedAppeal ctx (.por (literal (unary "NOT" (compileFormula f.val))) goal.val)) :
    Proof goal := by
  let code := compileFormulaProofs env f.val f.property
  let isTrue := Proof.mp extras code.whenTrue
  let nonNil := Proof.mp isTrue (trueImpliesNonNil (env.sourceOk .notTrueOrNotNil (by decide)) code.code)
  let negEq := Proof.mpNot nonNil
    (Source.notWhenNotNil.inst1 (env.sourceOk .notWhenNotNil (by decide)) code.code
      ((code.code =ᶠ n) ∨ᶠ (notTerm env.toArities code.code =ᶠ n)) rfl)
  have currentExact : Proof (¬ᶠ(notTerm env.toArities code.code =ᶠ n) ∨ᶠ goal) := by
    change CheckedAppeal ctx (.por (literal (unary "NOT" code.code.val)) goal.val)
    rw [code.code_eq]
    exact current
  exact Proof.mp negEq currentExact

end Silmaril.Milawa.Level11.Bridge
