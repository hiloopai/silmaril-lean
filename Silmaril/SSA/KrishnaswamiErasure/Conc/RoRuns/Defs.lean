module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolValidRo.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.PostP.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/RoRuns.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The set of parts of the calculus does not read the lockset of the obligation token. -/
def NoLockset (A : Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ (q : LPart 𝔸 W T.Fml) (O : Finset ℕ), q ∈ A → ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ A

end Ref

end SSA.Designated
