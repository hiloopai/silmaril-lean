module

public import Silmaril.SSA.RunEffects.ExitTags.Defs
public import Silmaril.SSA.RunCong.Interface.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Rules.Thms

/-! The four judgments of Neel Krishnaswami's *ssa-v2* calculus with
the effects of §7.1 and equality of pools valid on runs. -/

@[expose] public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k j : S.LTy} {𝓔 : CEffAlg T}

/-- Both equality flags denote pool equality. Partial typings use validity on
runs and total typings retain the original total safety relation. -/
def Meaning : CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Reserved.Reg μ L r P (𝓔.fx ε)
  | .lab μ L t N => Reserved.Lab μ L t N
  | .eqReg _ L r r' P => PoolRelRuns.Reg L r r' P
  | .eqLab _ L t t' N => PoolRelRuns.Lab L t t' N

end SSA.RunEffects.Judgment
