module

public import Silmaril.SSA.Krishnaswami.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqSemRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSemRen.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S}

/-- **The semantic equality of regions is kept by renaming.** -/
theorem CEqRegRev.ren {E : EqSemRev T} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} (h : CEqRegRev E L r r' P) (ρ : Ren Γ Δ) :
    CEqRegRev E (L.ren ρ) (r.ren ρ) (r'.ren ρ) (P.ren ρ) :=
  CEqRegRev.proof_ren h ρ

end Ref

end SSA
