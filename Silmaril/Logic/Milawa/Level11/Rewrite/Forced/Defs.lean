module

public import Silmaril.Logic.Milawa.Level11.Bridges.Formula
public import Silmaril.Logic.Milawa.Level11.Rewrite.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.ForcedArity

/-! The singleton clausification used by the source conditional rewrite tactics. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Rewrite

open Level1 (Appeal)

def forcedClause (f : Formula) : Clause := [compileFormula f]

def forcedClauses (formulas : List Formula) : Goals := formulas.map forcedClause

theorem compileFormula_arity {ctx : Context} {f : Formula}
    (codeOk : termAt ctx (compileFormula f) = true) : f.wellFormed ctx.hasArity = true :=
  Proofs.compileFormula_arity codeOk

/-- ACL2's clause builder commutes the formula compiler's second output and
applies modus ponens 2 to the checked singleton clause. -/
def proveForced {ctx : Context} (env : Bridge.FormulaEnv ctx) (f : Formula)
    (child : CheckedAppeal ctx (literal (compileFormula f))) : CheckedAppeal ctx f := by
  have terms := Bool.and_eq_true_iff.mp child.arity
  have wf := compileFormula_arity terms.1
  let compiled := Bridge.compileFormulaWith env f wf
  have exactChild : Proof (ArityFormula.neg (ArityFormula.eq compiled.code (Bridge.n (ctx := ctx)))) := by
    change CheckedAppeal ctx (literal compiled.code.val)
    rw [compiled.code_eq]
    exact child
  exact Proof.mpNot exactChild (Proof.commute compiled.whenFalse)

def proveForcedList {ctx : Context} (env : Bridge.FormulaEnv ctx) :
    (formulas : List Formula) → GoalVector ctx (forcedClauses formulas) →
      FormulaVector ctx formulas
  | [], _ => ⟨[], rfl, rfl⟩
  | f :: fs, input =>
    let (head, tail) := input.pop (clause := forcedClause f) rfl
    let result := proveForced env f head
    let rest := proveForcedList env fs tail
    ⟨result.appeal :: rest.proofs,
      by simp [result.claim_eq, rest.claims],
      Bool.and_eq_true_iff.mpr ⟨result.checked, rest.checked⟩⟩

def lowerForcedList (ctx : Context) (formulas : List Formula) (children : List Appeal) :
    Option (List Appeal) := do
  let input ← GoalVector.check ctx (forcedClauses formulas) children
  if formulas.isEmpty then some []
  else if env : Bridge.formulaEnvOk ctx = true then
    some (proveForcedList (Bridge.formulaEnv_of_ok env) formulas input).proofs
  else none

def ForcedBridge.general : ForcedBridge where
  clauses := some ∘ forcedClauses
  lower := lowerForcedList

end Silmaril.Milawa.Level11.Rewrite
