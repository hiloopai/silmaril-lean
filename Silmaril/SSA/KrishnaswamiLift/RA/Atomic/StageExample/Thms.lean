module

public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Atomic.StageExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Atomic.StageEff.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.RA.Atomic.StageExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageExample.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.RAV.Atomic

open _root_.SSA.Ref (CRuleD16)
open Designated Designated.Ref Designated.SC
open _root_.SSA.RAV _root_.SSA.RAV.Atomic _root_.SSA.RAV.Atomic.Counting
open Designated.RAV.Atomic
open Vff77e904.Ref (CEffAlg)
open V60339516.Ref (CDerOn)
open Nom SepAlg
open scoped Pointwise ProdAlg

open _root_.SSA.Std (SEOpD16 SBase)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Ax : CAx (iThr 𝔸)}

/-- The stage program has its specified type in either mode, for any axiom table. -/
theorem casOnce_der (μ : Mode) :
    CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (Vff77e904.RAV.Atomic.aEff (iThr 𝔸)) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ (.arr (.sum (.base SBase.val) .unit) postC Fx.one) casOnce
        (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) :=
  Proofs.casOnce_der μ

end SSA.V2cf150ea.RAV.Atomic
