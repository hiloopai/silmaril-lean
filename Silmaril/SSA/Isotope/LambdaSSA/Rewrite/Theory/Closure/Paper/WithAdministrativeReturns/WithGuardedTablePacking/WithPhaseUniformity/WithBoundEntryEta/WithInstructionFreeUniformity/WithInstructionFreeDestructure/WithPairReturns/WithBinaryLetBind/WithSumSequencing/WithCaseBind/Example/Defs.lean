module

public import Silmaril.SSA.Isotope.LambdaSSA.Defs
public import Silmaril.SSA.Isotope.Types.Defs

/-! # Case dispatch on a computed effectful sum

The fixture signature `Dispatch` has an effectful `pick` from `unit` to
`unit + unit` and an effectful `emit` from `unit` to `unit`. At the capture
`[unit, Y]`, `dispatch` calls `pick` on the newest capture and cases on the
result. The left arm calls `emit` and leaves through exit `1` with the
payload and the emitted value. The right arm returns the older capture `Y`
through exit `0`. `boundDispatch` binds the call once and cases on the
bound sum, with both arms weakened past it.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example

universe u

/-- Two effectful instructions: a sum-valued choice and a unit-valued emit. -/
inductive Dispatch : Type where
  | pick
  | emit

instance {τ : Type u} [TypeFormers τ] : HasTy Dispatch τ :=
  ⟨fun _ => Silmaril.unit, fun
    | .pick => Silmaril.coprod Silmaril.unit Silmaril.unit
    | .emit => Silmaril.unit⟩
instance : HasEff Dispatch Bool := ⟨fun _ => true⟩

/-- The left arm: emit on the payload, leave through exit `1`. -/
def emitArm : Region Dispatch := .br 1 (.pair (.var 0) (.op .emit (.var 0)))

/-- The right arm: return the older capture through exit `0`. -/
def captureArm : Region Dispatch := .br 0 (.var 2)

def dispatch : Region Dispatch := .case (.op .pick (.var 0)) emitArm captureArm

def boundDispatch : Region Dispatch :=
  .let₁ (.op .pick (.var 0)) (.case (.var 0) (.br 1 (.pair (.var 0) (.op .emit (.var 0)))) (.br 0 (.var 3)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example
