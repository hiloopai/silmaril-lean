module

public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs

/-! The singleton clause of an arbitrary formula in ACL2 8.7.

- SHA-256 `75b332c85a1038678ad80bd097aadd348538662d86d9b54f2e4f92385d02d171` [clauses/compiler.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/compiler.lisp)
- SHA-256 `14b9cd0fc65003d72b26ad23009ae567457f09f638b77637ba4fd171a530131c` [build/formula-compiler.lisp](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/formula-compiler.lisp)
-/

@[expose] public section

namespace Silmaril.Milawa.Level4.FormulaFromClause

open AuxSplit (ifTerm literal)

def compileFormula : Formula → Term
  | .pequal lhs rhs => .call "EQUAL" (.cons lhs (.cons rhs .nil))
  | .pnot f => ifTerm ⟨compileFormula f, .quote .nil, .quote .truth⟩
  | .por a b => ifTerm ⟨compileFormula a, .quote .truth, compileFormula b⟩

def compiledClause (f : Formula) : Formula := literal (compileFormula f)

def SourceGuard (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  method = "CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE" ∧
    extrasNil = true ∧ premises = [compiledClause claim]

/-- The source checks the literal of the singleton compiled clause. -/
def sourceOk (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  method == "CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE" && extrasNil &&
    decide (premises = [compiledClause claim])

end Silmaril.Milawa.Level4.FormulaFromClause
