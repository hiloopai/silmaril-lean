module

public import Silmaril.SSA.ResumptionModel.Fixed.Thms

/-! # The unrestricted powerset obstruction for named segments (G4) -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u

/-- Elements fixed by all finite permutations. -/
def Static (𝔸 Y : Type u) [Nominal 𝔸 Y] := {y : Y // ∀ π : FinPerm 𝔸, π • y = y}

variable {𝔸 P L Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Y]

/-- The layer of wait-fixed segments invariant under renaming away from the environment. -/
def Invariant (E : Seg.NEnv 𝔸 P L) (s : (Seg.segN 𝔸 E).T Y) : Prop :=
  ∀ π : FinPerm 𝔸, (∀ a ∈ E.G, π a = a) → ∀ p, Renames π (s.1.1 p) (s.1.1 (π • p))

end Silmaril.SSA.ResumptionModel
