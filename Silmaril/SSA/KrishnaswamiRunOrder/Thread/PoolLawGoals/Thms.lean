module

public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolGoals.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoals.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- **The goals for the laws of threads and locks hold** (equations.md 4.12), at a model whose
machine is equivariant, invents no name, and has only actions that do not consult the frame, with
(W1). -/
theorem poolThreadLaws (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLaws T Es 𝓔 :=
  proof_poolThreadLaws hE hI hW1 hL Es 𝓔

end Ref

end SSA.RunOrder
