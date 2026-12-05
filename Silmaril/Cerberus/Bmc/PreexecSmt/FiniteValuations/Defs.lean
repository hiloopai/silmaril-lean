module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs

/-! Share RF and clock declarations across an explicitly supplied finite list
of valuations. This is not a translation of source guards or SSA values. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations

open Preexec Silmaril.Logic.Smt

/-- Common range checks precede the disjunction of complete valuation bodies.
An empty valuation domain has a false disjunction. -/
def script {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ) : Script :=
  CatSmt.script (WitnessSmt.declarations (ids p).length)
    (WitnessSmt.ranges (ids p).length ++ [CatSmt.anyTerms
      (domain.map fun v => CatSmt.allTerms (WitnessSmt.bodyTerms (m.fixed v)))])

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations
