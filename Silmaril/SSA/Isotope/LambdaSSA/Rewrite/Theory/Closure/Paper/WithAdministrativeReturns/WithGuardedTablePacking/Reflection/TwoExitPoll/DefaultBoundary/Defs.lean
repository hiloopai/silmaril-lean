module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithConstructorCaseOperands.Defs

/-! # A constructor case in the first request operand of a cyclic poll -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DefaultBoundary

open Paper.WithAdministrativeReturns.BitFragment.Recursive (Code)

def poll : Poll := ⟨false, true, true, false⟩

def exitBody {n : Nat} : Code 3 (n + 1) :=
  .ask true (.read 0) (.ret 1 0) (.ret 2 0)

/-- The first request reads the current header Bit directly. -/
def direct : Spelling poll :=
  ⟨.ask false (.read 0) exitBody (.ret 0 0), rfl⟩

/-- Change only the operand of the first visible request to a
constructor-known case whose selected payload is the header Bit. -/
def withKnown : Spelling poll :=
  ⟨.ask false (.known false 0 1) exitBody (.ret 0 0), rfl⟩

/-- The alias and unit-binder spelling of the same poll. -/
def withAlias : Spelling poll :=
  ⟨.letBit (.ret 0 0)
    (.ask false (.known false 0 2) (.letUnit exitBody) (.ret 0 0)), rfl⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DefaultBoundary
