module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Uflia.Defs
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.Uflia

public section

/-! # End-to-end checked ground UFLIA entailment -/

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample

open NelsonOppen.UfliaBridge

/-- The nonclausal runner proves the goal via the projected Nelson–Oppen receipt. -/
theorem entails : (Uflia.room RefutationExample.signature).Entails (sourceTheory []) goal :=
  Proofs.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample.entails

/-- Withholding the theory receipt makes the solver return unknown on the same query. -/
theorem missingReceipt_unknown : solve refutation none missingOracle = none :=
  Proofs.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample.missingReceipt_unknown

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample
