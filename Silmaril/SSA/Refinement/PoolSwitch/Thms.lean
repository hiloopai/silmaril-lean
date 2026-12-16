module

public import Silmaril.SSA.Refinement.PoolSwitch.Defs
import Silmaril.Proofs.SSA.Refinement.PoolSwitch.Satisfaction

/-!
# When does the historical law table hold on runs?

Independent characterization of the obstacle in Neel Krishnaswami's `ssa-v2` §4.14.
-/

public section

namespace SSA.Designated.Ref.PoolSwitch

open _root_.SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}

/-- Given inner satisfaction and the fourteen run laws, this condition is necessary and sufficient. -/
theorem sat_iff_validSwaps
    (inner : (EqSem.poolR T hE hI hW1 hL).Sat Es 𝓔 Ax false)
    (threads : PoolThreadLawsR T Es 𝓔) :
    (EqSem.poolR T hE hI hW1 hL).Sat Es 𝓔 Ax true ↔ ValidSwaps T :=
  Proofs.sat_iff_validSwaps hE hI hW1 hL inner threads

end SSA.Designated.Ref.PoolSwitch
