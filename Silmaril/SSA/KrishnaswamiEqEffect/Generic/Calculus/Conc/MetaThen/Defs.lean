module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaStoup.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaThen.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaThen.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

def CRuleD16.NoThen (R : Bool → CRuleD16 → Prop) (b : Bool) (c : CRuleD16) : Prop :=
  (R b c ∧ c ≠ .thenReg ∧ c ≠ .thenLab) ∨ (b = false ∧ c = .subEffectReg) ∨
    ((R b .eqEffectReg ∨ R b .eqEffectLab) ∧ (c = .effReg ∨ c = .effLab))

def CJudg.ThenOK (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg b L r r' P => CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P)
  | .eqLab b L t t' M => CDerOn 𝒪 𝓔 Ax R (.eqLab b L t t' M)

end Ref

end SSA.Va743ddf4
