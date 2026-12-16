module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqPoolBridge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- **The bridge, (P9) (a).** -/
theorem poolBridgeD16 (T : ThrModelD16 I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : PoolBridgeD16 T :=
  proof_poolBridgeD16 T hE hI hW1

variable {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-- Two regions that are valid and are two trees of the model that agree along frames, before one
continuation, show the same as pools at each part of the precondition.  The agreement may use
that the two trees of the model are safe as thread trees with the part. -/
theorem AgreeAtD16.poolEqAt (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyRD16 T.parts Γ l}
    {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : AgreeAtD16 s s' P) (hv : CValidRegD16 L s P)
    (hv' : CValidRegD16 L s' P) : PoolEqAtD16 s s' P :=
  AgreeAtD16.proof_poolEqAt hE hI hW1 hL h hv hv'

end Ref

end SSA
