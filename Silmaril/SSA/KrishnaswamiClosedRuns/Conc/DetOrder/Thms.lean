module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.EffRConv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Conc.DetOrder

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Conc/DetOrder.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-order.md. -/

public section

namespace SSA.V4b3f8f5b.SC

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Krishnaswami's determinacy rule for equality of pools on runs, assuming (C).
(I0) supplies the refinement of a choice by its left branch. -/
theorem EqSemRuns.pool_detSoundOrder (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hC : Pool.DetConv I.Mt T.sem) :
    EqSemRuns.DetSoundOrder (EqSemRuns.pool T hE hI hW1 hL) :=
  EqSemRuns.proof_pool_detSoundOrder hE hI hW1 hL hnb hC

end SSA.V4b3f8f5b.SC
