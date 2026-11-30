module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DefaultBoundary.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithConstructorCaseOperands.WithUnaryReturn.Defs

/-! # A certified poll with unary return fusion in its first producer -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.MinimalRepair

open DefaultBoundary (poll exitBody)

/-- A nested unit let returns the current Bit before the first request.
The backedge and both ordered exits are the same as in the direct spelling. -/
def withNestedLet : Spelling poll :=
  ⟨.letBit (.letUnit (.ret 0 0)) (.ask false (.read 0) exitBody (.ret 0 0)), rfl⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.MinimalRepair
