module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEtaLab.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# (S7) η for `∧`, `⊤` and `0` (notes/concurrent/theorems.md 6.1)

* `CDerOn.and_eta_inv`: **∧-η, from right to left**: `t : M₁ ∧ M₂` gives `⟨π₁ t, π₂ t⟩ : M₁ ∧ M₂`, by
  the rules.  From left to right is not here: `⟨π₁ t, π₂ t⟩ : M₁ ∧ M₂` gives `t : M₁ ∧ M₂'` and
  `t : M₁' ∧ M₂`, and no rule gives `t : M₁ ∧ M₂` from the two, since `⊓` joins the preconditions and
  keeps the common predicates only, so that `M₁ ⊓ M₁'` is not below `M₁`.
* `CDerOn.top_eta`: **⊤-η, from left to right**: `⊤` has the type of any term of type `⊤`.
* `CDerOn.zero_eta`: **0-η, both ways**: with a value of type `0`, every region has every type.
* `CDerOn.andEta_right`, `CDerOn.topEta_left`, `CDerOn.zeroEta_left`: the rules of equality with the
  typing of one side, or of none.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

section Eta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- **(S7), ∧-η, from right to left**: `t : M₁ ∧ M₂` gives `⟨π₁ t, π₂ t⟩ : M₁ ∧ M₂`, by the rules. -/
theorem CDerOnD16.and_eta_inv (h₁ : R false .fst) (h₂ : R false .snd) (h₃ : R false .pair)
    {t : CTmD16 T Γ l (.lab (.prod k k'))} {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t (.prod M₁ M₂))) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.pair (.fst t) (.snd t)) (.prod M₁ M₂)) :=
  .pair h₃ _ (.fst h₁ _ h) (.snd h₂ _ h)

/-- **(S7), ⊤-η, from left to right**: `⊤` has the type of a term of type `⊤`. -/
theorem CDerOnD16.top_eta (hc : R false .top) (M : LTyRD16 T.parts Γ .top) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ L .top M) := by
  cases M
  exact .top hc _

variable (hS : ∀ c, c.isGen = true → R false c)

include hS

/-- **(S7), 0-η, both ways**: with a value of type `0`, every region has every type at every
effect: no environment has a value for it. -/
theorem CDerOnD16.zero_eta (u : Tm S .pure Γ .zero) (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ)
    (ε : 𝓔.E Γ) : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .of_bot hS fun γ _ _ => (T.parts.val u γ).elim

/-- The rule 0-η with no typing. -/
theorem CDerOnD16.zeroEta_left {b : Bool} (hc : R b .zeroEta) (u : Tm S .pure Γ .zero)
    (r r' : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L r r' P) :=
  .zeroEta hc u (CDerOnD16.zero_eta hS u r P 𝓔.one) (CDerOnD16.zero_eta hS u r' P 𝓔.one)

omit hS in
/-- The rule ∧-η with the typing of the right side only. -/
theorem CDerOnD16.andEta_right {b : Bool} (hc : R b .andEta) (h₁ : R false .fst)
    (h₂ : R false .snd) (h₃ : R false .pair) {t : CTmD16 T Γ l (.lab (.prod k k'))}
    {M : LTyRD16 T.parts Γ (.prod k k')}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab .part L t M)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqLab b L (.pair (.fst t) (.snd t)) t M) := by
  cases M with
  | prod M₁ M₂ => exact .andEta hc (h.and_eta_inv h₁ h₂ h₃) h

omit hS in
/-- The rule ⊤-η with the typing of the left side only. -/
theorem CDerOnD16.topEta_left {b : Bool} (hc : R b .topEta) (ht : R false .top)
    {t : CTmD16 T Γ l (.lab .top)} {M : LTyRD16 T.parts Γ .top}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab .part L t M)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqLab b L t .top M) :=
  .topEta hc h (CDerOnD16.top_eta ht M)

end Eta

end Ref

end SSA
