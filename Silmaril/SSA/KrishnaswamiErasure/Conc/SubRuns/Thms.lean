module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.PostP.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SubRuns.lean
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
  {L L' : LTyR T.parts Γ l} {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLe T)

/-- **Subsumption on runs, along an equation of pools**: if `r = r' : P` at `L`, and `r'` is valid
on runs for `L'` from `P`, then `r` is. -/
theorem _root_.SSA.Designated.SC.CEqReg.validRuns_ofPool
    (h : CEqReg (EqSem.ofPool T hE hI hW1 hL hdag) L r r' P)
    (hv : (scRuns T).ValidReg L' r' P) : (scRuns T).ValidReg L' r P :=
  SafeRel.ValidReg.sub_le (scRuns_sub_le hW1)
    (fun γ ρ hρ D hD hK => (h γ ρ hρ D hD hK).2.2.1) hv

/-- The same from the right side to the left one. -/
theorem _root_.SSA.Designated.SC.CEqReg.validRuns_ofPool_symm
    (h : CEqReg (EqSem.ofPool T hE hI hW1 hL hdag) L r r' P)
    (hv : (scRuns T).ValidReg L' r P) : (scRuns T).ValidReg L' r' P :=
  SafeRel.ValidReg.sub_le (scRuns_sub_le hW1)
    (fun γ ρ hρ D hD hK => (h γ ρ hρ D hD hK).2.2.2) hv

end Ref

end SSA.Designated
