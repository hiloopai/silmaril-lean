module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaEtaLab.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEtaLab.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

section Eta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- **(S7), ∧-η, from right to left**: `t : M₁ ∧ M₂` gives `⟨π₁ t, π₂ t⟩ : M₁ ∧ M₂`, by the rules. -/
theorem CDerOn.and_eta_inv (h₁ : R false .fst) (h₂ : R false .snd) (h₃ : R false .pair)
    {t : CTm T Γ ξ l (.lab (.prod k k'))} {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t (.prod M₁ M₂))) :
    CDerOn Sg 𝓔 Ax R (.lab μ L (.pair (.fst t) (.snd t)) (.prod M₁ M₂)) :=
  .pair h₃ _ (.fst h₁ _ h) (.snd h₂ _ h)

/-- **(S7), ⊤-η, from left to right**: `⊤` has the type of a term of type `⊤`. -/
theorem CDerOn.top_eta (hc : R false .top) (M : LTyR T.parts Γ .top) :
    CDerOn Sg 𝓔 Ax R (.lab (ξ := ξ) μ L .top M) := by
  cases M
  exact .top hc _

variable (hS : ∀ c, c.isGen = true → R false c)

include hS

/-- **(S7), 0-η, both ways**: with a value of type `0`, every region has every type at every
effect: no environment has a value for it. -/
theorem CDerOn.zero_eta (u : Tm S .pure Γ .zero) (r : CTm T Γ ξ l .reg) (P : CAssn T Γ)
    (ε : 𝓔.E Γ) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .of_bot hS fun γ _ _ => (T.parts.val u γ).elim

/-- The rule 0-η with no typing. -/
theorem CDerOn.zeroEta_left {b : Bool} (hc : R b .zeroEta) (u : Tm S .pure Γ .zero)
    (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P) :=
  .zeroEta hc u (CDerOn.zero_eta hS u r P 𝓔.one) (CDerOn.zero_eta hS u r' P 𝓔.one)

omit hS in
/-- The rule ∧-η with the typing of the right side only. -/
theorem CDerOn.andEta_right {b : Bool} (hc : R b .andEta) (h₁ : R false .fst)
    (h₂ : R false .snd) (h₃ : R false .pair) {t : CTm T Γ ξ l (.lab (.prod k k'))}
    {M : LTyR T.parts Γ (.prod k k')}
    (h : CDerOn Sg 𝓔 Ax R (.lab .part L t M)) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L (.pair (.fst t) (.snd t)) t M) := by
  cases M with
  | prod M₁ M₂ => exact .andEta hc (h.and_eta_inv h₁ h₂ h₃) h

omit hS in
/-- The rule ⊤-η with the typing of the left side only. -/
theorem CDerOn.topEta_left {b : Bool} (hc : R b .topEta) (ht : R false .top)
    {t : CTm T Γ ξ l (.lab .top)} {M : LTyR T.parts Γ .top}
    (h : CDerOn Sg 𝓔 Ax R (.lab .part L t M)) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L t .top M) :=
  .topEta hc h (CDerOn.top_eta ht M)

end Eta

end Ref

end SSA.RunOrder
