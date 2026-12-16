module

public import Silmaril.SSA.KrishnaswamiProtocols.Sig.ThrSig.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Des.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Syntax/Sig/ThrSig.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA

open _root_.SSA.Ref

/-- `S` with the eight thread operations, for the base types `𝒩.tid` and `𝒩.lck`. -/
@[reducible]
def Sig.ThrDes.withThr {S : Sig} (𝒩 : S.ThrDes) : Sig :=
  S.addOps ThrOp (ThrOp.src 𝒩.tid 𝒩.lck) (ThrOp.trg 𝒩.tid 𝒩.lck)

end SSA
