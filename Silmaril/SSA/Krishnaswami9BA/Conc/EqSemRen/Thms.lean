module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSemRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqSemRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSemRen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

/-- **The semantic equality of regions is kept by renaming.** -/
theorem CEqReg9BA.ren {E : EqSemD16 T} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} (h : CEqReg9BA E L r r' P) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    CEqReg9BA E (L.ren ρ.all) (r.ren ρ) (r'.ren ρ) (P.ren ρ.all) :=
  CEqReg9BA.proof_ren h ρ

end Ref

end SSA
