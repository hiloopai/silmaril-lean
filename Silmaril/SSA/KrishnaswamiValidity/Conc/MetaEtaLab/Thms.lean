module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaEtaLab.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEtaLab.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

section Eta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- **(S7), ∧-η, from right to left**: `t : M₁ ∧ M₂` gives `⟨π₁ t, π₂ t⟩ : M₁ ∧ M₂`, by the rules. -/
theorem Graded.CDerOn.and_eta_inv (h₁ : R false .fst) (h₂ : R false .snd) (h₃ : R false .pair)
    {t : CTm9BA T Γ ξ l (.lab (.prod k k'))} {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t (.prod M₁ M₂))) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ L (.pair (.fst t) (.snd t)) (.prod M₁ M₂)) :=
  .pair h₃ _ (.fst h₁ _ h) (.snd h₂ _ h)

/-- **(S7), ⊤-η, from left to right**: `⊤` has the type of a term of type `⊤`. -/
theorem Graded.CDerOn.top_eta (hc : R false .top) (M : LTyRD16 T.parts Γ .top) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab (ξ := ξ) μ L .top M) := by
  cases M
  exact .top hc _

variable (hS : ∀ c, c.isGen = true → R false c)

include hS

/-- **(S7), 0-η, both ways**: with a value of type `0`, every region has every type at every
effect: no environment has a value for it. -/
theorem Graded.CDerOn.zero_eta (u : Tm S .pure Γ .zero) (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ)
    (ε : 𝓔.E Γ) : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .of_bot hS fun γ _ _ => (T.parts.val u γ).elim

/-- The rule 0-η with no typing. -/
theorem Graded.CDerOn.zeroEta_left {b : Bool} (hc : R b .zeroEta) (u : Tm S .pure Γ .zero)
    (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P) :=
  .zeroEta hc u (Graded.CDerOn.zero_eta hS u r P 𝓔.one) (Graded.CDerOn.zero_eta hS u r' P 𝓔.one)

omit hS in
/-- The rule ∧-η with the typing of the right side only. -/
theorem Graded.CDerOn.andEta_right {b : Bool} (hc : R b .andEta) (h₁ : R false .fst)
    (h₂ : R false .snd) (h₃ : R false .pair) {t : CTm9BA T Γ ξ l (.lab (.prod k k'))}
    {M : LTyRD16 T.parts Γ (.prod k k')}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab .part L t M)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqLab b L (.pair (.fst t) (.snd t)) t M) := by
  cases M with
  | prod M₁ M₂ => exact .andEta hc (h.and_eta_inv h₁ h₂ h₃) h

omit hS in
/-- The rule ⊤-η with the typing of the left side only. -/
theorem Graded.CDerOn.topEta_left {b : Bool} (hc : R b .topEta) (ht : R false .top)
    {t : CTm9BA T Γ ξ l (.lab .top)} {M : LTyRD16 T.parts Γ .top}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab .part L t M)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqLab b L t .top M) :=
  .topEta hc h (Graded.CDerOn.top_eta ht M)

end Eta

end Ref

end SSA
