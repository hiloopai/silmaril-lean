module

public import Silmaril.SSA.ResumptionModel.Final.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Final

/-! # Finality for bounded named segment observations (G4) -/

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA.Nom
universe u
variable {𝔸 Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] {D : Profile 𝔸}

/-- Each state in any such system has a unique interpretation in a single
nominal carrier in the same universe. Neither image finiteness nor an
enumeration commuting with name permutations is required. -/
theorem exists_final (C : Rule D Fml X) : ∃ B : System C, IsFinal B :=
  Proofs.exists_final C

end Silmaril.SSA.ResumptionModel
