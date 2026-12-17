module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaStoup.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaStoup.lean`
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
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ}

structure StoupRules (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) :
    Prop where
  gen : ∀ c, c.isGen = true → R false c
  part : CRuleD16.HasPart R
  wk : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k}, CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) → ∀ A : S.Ty,
    CDerOn 𝒪 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk)
  wkG : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}, CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) →
    ∀ A : S.Ty, CDerOn 𝒪 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG M.wk)
  frameLab : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}, CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) →
    ∀ F : CAssn T Γ, CDerOn 𝒪 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  frameReg : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ}, CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) →
    ∀ F : CAssn T Γ, CDerOn 𝒪 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  eqEff : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → ∀ c, c.isStoupEq = true → R false c ∧ R b c

def CJudg.StoupOK (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) (ξ := ξ) (l := l) μ M r P ε => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ ξ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDerOn 𝒪 𝓔 Ax R (.lab μ' L t (M.star F)) →
      CDerOn 𝒪 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε)
  | .lab (Γ := Γ) (ξ := ξ) (l := l) μ M s K => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ ξ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDerOn 𝒪 𝓔 Ax R (.lab μ' L t (M.star F)) →
      CDerOn 𝒪 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.Va743ddf4
