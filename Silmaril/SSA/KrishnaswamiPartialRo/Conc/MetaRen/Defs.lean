module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V60339516

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}

/-- Extend the context by one ghost variable. -/
noncomputable def CJudg.wkG (A : S.Ty) : CJudg T 𝓔 → CJudg T 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wkG M.wk
  | .eqReg b L r r' P => .eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk
  | .eqLab b L t t' M => .eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk

end Ref
end SSA.V60339516
