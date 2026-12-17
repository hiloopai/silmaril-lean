module

public import Silmaril.SSA.KrishnaswamiRelabelSound.Thread.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.EraseAct.Thms

/-!
# Erased syntax over the base actions

Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EraseAct.lean` at
`b386361f1474bef0a1fa8e1767dde391a16f02b7`. The denotation and its proofs
use only an interpretation and thread model. Their original public header
also exposes RA results. Export the same constants to keep one recursion on syntax.
-/

@[expose] public section

namespace SSA.RelabelSound

open Nom SepAlg

/-- The generic inclusion and the inclusion used by the earlier denotation are identical. -/
theorem ghostIncl_eq (𝔸 : Type) (S₀ : ActSig.{0}) {Srt : Type} (El : Srt → Type) (W : Type)
    [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
    [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] :
    ghostIncl 𝔸 S₀ El W = SSA.RAV.ghostIncl 𝔸 S₀ El W := rfl

namespace Tree
export SSA.Tree (relabel₀_bind relabel₀_dagger relabel₀_thrOp₀_bind relabel₀_stop₀)
end Tree

namespace Ref
export SSA.Designated.Ref (ESem₀ ESemIncl)
namespace Interpretation
export SSA.Designated.Ref.Interpretation (inclG)
end Interpretation
end Ref

namespace ETm
export SSA.Designated.ETm (den₀ relabel_den₀ relabel_den₀_reg supports_den₀)
end ETm

end SSA.RelabelSound
