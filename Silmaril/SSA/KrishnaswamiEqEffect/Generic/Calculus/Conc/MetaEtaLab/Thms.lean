module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaEtaLab.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaEtaLab.lean`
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
  {Γ : Ctx S}
      {ξ : Comp Γ}

section Eta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem CDerOn.and_eta_inv (h₁ : R false .fst) (h₂ : R false .snd) (h₃ : R false .pair)
    {t : CTm T Γ ξ l (.lab (.prod k k'))} {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t (.prod M₁ M₂))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L (.pair (.fst t) (.snd t)) (.prod M₁ M₂)) :=
  .pair h₃ _ (.fst h₁ _ h) (.snd h₂ _ h)

theorem CDerOn.top_eta (hc : R false .top) (M : LTyR T.parts Γ .top) :
    CDerOn 𝒪 𝓔 Ax R (.lab (ξ := ξ) μ L .top M) := by
  cases M
  exact .top hc _

variable (hS : ∀ c, c.isGen = true → R false c)

include hS

theorem CDerOn.zero_eta (u : Tm S .pure Γ .zero) (r : CTm T Γ ξ l .reg) (P : CAssn T Γ)
    (ε : 𝓔.E Γ) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  .of_bot hS fun γ _ _ => (T.parts.val u γ).elim

theorem CDerOn.zeroEta_left {b : Bool} (hc : R b .zeroEta) (u : Tm S .pure Γ .zero)
    (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L r r' P) :=
  .zeroEta hc u (CDerOn.zero_eta hS u r P 𝓔.one) (CDerOn.zero_eta hS u r' P 𝓔.one)

omit hS in
theorem CDerOn.andEta_right {b : Bool} (hc : R b .andEta) (h₁ : R false .fst)
    (h₂ : R false .snd) (h₃ : R false .pair) {t : CTm T Γ ξ l (.lab (.prod k k'))}
    {M : LTyR T.parts Γ (.prod k k')}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L t M)) :
    CDerOn 𝒪 𝓔 Ax R (.eqLab b L (.pair (.fst t) (.snd t)) t M) := by
  cases M with
  | prod M₁ M₂ => exact .andEta hc (h.and_eta_inv h₁ h₂ h₃) h

omit hS in
theorem CDerOn.topEta_left {b : Bool} (hc : R b .topEta) (ht : R false .top)
    {t : CTm T Γ ξ l (.lab .top)} {M : LTyR T.parts Γ .top}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L t M)) :
    CDerOn 𝒪 𝓔 Ax R (.eqLab b L t .top M) :=
  .topEta hc h (CDerOn.top_eta ht M)

end Eta

end Ref

end SSA.Va743ddf4
