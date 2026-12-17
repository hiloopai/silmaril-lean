module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaStoup.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaThen.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaThen.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

def CRule.NoThen (R : Bool → CRule → Prop) (b : Bool) (c : CRule) : Prop :=
  (R b c ∧ c ≠ .thenReg ∧ c ≠ .thenLab) ∨ (b = false ∧ c = .subEffectReg) ∨
    ((R b .eqEffectReg ∨ R b .eqEffectLab) ∧ (c = .effReg ∨ c = .effLab))

def CJudg.ThenOK (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRule → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg b L r r' P => CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P)
  | .eqLab b L t t' M => CDerOn 𝒪 𝓔 Ax R (.eqLab b L t t' M)

end Ref

end SSA.V029ee33c
