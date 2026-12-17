module

public import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Atomic.StageSound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.RA.Atomic.StageExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageExample.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.RunOrder.Ref

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting _root_.SSA.Designated.RAV.Atomic

open _root_.SSA.Std (SEOpD16 SPOp SBase)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Designated.Ref.CAx (iThr 𝔸)}

/-- **The derivation**, in each mode, with the rules but `ro-inv` and `eq-effect`: from `obs(⊤, ∅)`
the program exits at `x` with `postC`.  The exchange of `alloc_at` is
`c ↦ 0 ∗ obs(⊤, ∅) ∗ emp ⊢ lock(c)(0) ∗ obs(⊤, ∅)`; that of `cas` is
`obs(⊤, ∅) ∗ take[x] ⊢ put[x] ∗ (take[x] ∗ obs(⊤, ∅))`, where `put[x]` is `emp` at each result:
`lock(c)(1)` at the success and nothing at a failure.  At the exit a failure `ιl y` has `y ≠ 0`
and a part in `lock(c)(y)`, so `y = 1` (`iapp_other`). -/
theorem casOnce_der (μ : Mode) :
    CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) (aEff (iThr 𝔸)) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ (.arr (.sum (.base SBase.val) .unit) postC Fx.one) casOnce
        (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) :=
  proof_casOnce_der μ

end

end RAV.Atomic

end SSA.RunOrder
