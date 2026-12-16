module

public import Silmaril.SSA.MixedSafety.Typed.Defs
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Cell.Thms

/-! A unit-valued typed observation testing for a proof-only atomic cell.
It needs no distinguished name or heap address. -/

@[expose] public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.Ref SSA.Nom
open scoped ProdAlg

abbrev Cells (𝔸 F : Type) := FMap 𝔸 (ACell F)

variable {𝔸 H F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 H] [Nominal 𝔸 F]
  {S : Sig} (I : ModelD16 𝔸 S (H × Cells 𝔸 F))

/-- Functional because the result sort has one element. Permutations
preserve the presence of some cell. -/
def needsCell : AssnD16 I [.unit] where
  sat _ := {w | w.2.dom.Nonempty}
  smul_mem π _ w hw := by
    change (π • w.2).dom.Nonempty
    rw [FMap.smul_dom]
    exact Finset.Nonempty.map hw

end Silmaril.SSA.MixedSafety
