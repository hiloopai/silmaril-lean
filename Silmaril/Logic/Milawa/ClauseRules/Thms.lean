module

public import Silmaril.Logic.Milawa.ClauseRules.Defs
import Silmaril.Proofs.Logic.Milawa.ClauseRules.Factor
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.ClauseRules

variable {ctx : Context}

/-- The guard's claim uses a nonempty assignment and source order. -/
theorem factorFormula_iff {term : Term} {assignment : Assignment} {claim : Formula} :
    factorFormula term assignment = some claim ↔
      ∃ entry rest, assignment = entry :: rest ∧
        Formula.por (Level1.disjoin (bindingNegation entry) (rest.map bindingNegation))
          (.pequal term (factor assignment term)) = claim :=
  Builders.Proofs.factorFormulaShape

/-- Typed correspondence of the source guard after decoding the extras tuple and map. -/
theorem factorCheck_iff {method : String} {claim : Formula} {children : List Formula}
    {extras : Option FactorExtras} :
    factorCheck ctx method claim children extras = true ↔
      method = "CLAUSE.FACTOR-BLDR" ∧ children = [] ∧
        ∃ e, extras = some e ∧ Builders.TermOK ctx e.term ∧
          (∀ entry ∈ e.assignment, Builders.TermOK ctx entry.1) ∧
          factorFormula e.term e.assignment = some claim := by
  cases extras <;> simp [factorCheck, List.all_eq_true, and_assoc]

theorem factorCheck_derives (basis : FactorBasis ctx) (normal : Builders.NormalArities ctx)
    {method : String} {claim : Formula} {children : List Formula} {extras : Option FactorExtras}
    (accepted : factorCheck ctx method claim children extras = true) : Level1.Derives ctx claim :=
  Builders.Proofs.factorCheckDerives basis normal accepted

theorem factorCheck_witness (basis : FactorBasis ctx) (normal : Builders.NormalArities ctx)
    {method : String} {claim : Formula} {children : List Formula} {extras : Option FactorExtras}
    (accepted : factorCheck ctx method claim children extras = true) :
    ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  Level1.derives_witness (factorCheck_derives basis normal accepted)

end Silmaril.Milawa.ClauseRules
