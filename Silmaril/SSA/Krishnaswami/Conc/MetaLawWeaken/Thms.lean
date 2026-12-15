module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawLeft.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaLawWeaken

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawWeaken.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S7) `exhale-weaken`, both ways, and η for `∧`, `⊤` and `0`
(notes/concurrent/theorems.md 6.1)

For a derivation without `ro-inv` and `eq-effect`, with a set of rules that has those of the block
of (S6).  No condition on the effect algebra, and the effect is kept.

* `CDerOn.exhale_weaken`: **`exhale-weaken`, from left to right**: `exhale x. Q; r` typed at a
  precondition that entails `Q₀[e/x] ∗ F`, for `Q₀ ⊢ Q`, gives `exhale x. Q₀; r` typed there.  At a
  leaf of the block the rule has its own `e₁` and `F₁`, and `Q` is determinate, so `e = e₁` and the
  frame is in `F₁`: the rule is used again at `Q₀`, `e₁`, `F₁`.
* `CDerOn.exhale_widen`: **from right to left**: `exhale x. Q₀; r` typed, for `Q₀ ⊢ Q` and `Q`
  determinate, gives `exhale x. Q; r` typed, at the same precondition.
* `CDerOn.exhaleWeaken_left`, `CDerOn.exhaleWeaken_right`: the law with the typing of one side.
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
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- A family below a determinate family is determinate. -/
theorem Assn.determinate_of_entails {A : S.Ty} {Q₀ Q : Assn I (A :: Γ)} (h : Q₀.Entails Q)
    (hd : ∀ γ, (Q.fam γ).Determinate) : ∀ γ, (Q₀.fam γ).Determinate :=
  Assn.proof_determinate_of_entails h hd

/-- A determinate family, with one more variable in the context. -/
theorem Assn.determinate_ren_wk_lift {A Y : S.Ty} {Q : Assn I (A :: Γ)}
    (hd : ∀ γ, (Q.fam γ).Determinate) :
    ∀ δ : I.env (Y :: Γ), ((Q.ren Ren.wk.lift).fam δ).Determinate :=
  Assn.proof_determinate_ren_wk_lift hd

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.exhale_weaken_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q Q₀ : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (e : Tm S .pure Γ A)
      (F P' : CAssn T Γ), t = .exhale A Q r → Q₀.Entails Q → P'.Entails P →
      P'.Entails ((liftA T (Q₀.subst e)).star F) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q₀ r) P' ε) :=
  @GenReg.proof_exhale_weaken_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS h

theorem GenReg.exhale_widen_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q₀ Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (P' : CAssn T Γ),
      t = .exhale A Q₀ r → Q₀.Entails Q → (∀ γ, (Q.fam γ).Determinate) → P'.Entails P →
      CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q r) P' ε) :=
  @GenReg.proof_exhale_widen_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S7), `exhale-weaken`, from left to right**: `Γ | k : L ⊢ exhale x. Q; r : P ! ε` with
`P ⊢ Q₀[e/x] ∗ F` and `Q₀ ⊢ Q` gives `Γ | k : L ⊢ exhale x. Q₀; r : P ! ε`. -/
theorem CDerOn.exhale_weaken {A : S.Ty} {Q Q₀ : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg}
    (e : Tm S .pure Γ A) (F : CAssn T Γ) (hQ : Q₀.Entails Q)
    (hF : P.Entails ((liftA T (Q₀.subst e)).star F))
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q₀ r) P ε) :=
  GenReg.exhale_weaken_aux hS (h.gen_reg hS hI hE hE') Q Q₀ r e F P rfl hQ (fun _ _ hw => hw) hF

/-- **(S7), `exhale-weaken`, from right to left**: `Γ | k : L ⊢ exhale x. Q₀; r : P ! ε` with
`Q₀ ⊢ Q` and `Q` determinate gives `Γ | k : L ⊢ exhale x. Q; r : P ! ε`. -/
theorem CDerOn.exhale_widen {A : S.Ty} {Q₀ Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg}
    (hQ : Q₀.Entails Q) (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q₀ r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.exhale A Q r) P ε) :=
  GenReg.exhale_widen_aux hS (h.gen_reg hS hI hE hE') Q₀ Q r P rfl hQ hd fun _ _ hw => hw

/-- The law `exhale-weaken` with the typing of the left side only. -/
theorem CDerOn.exhaleWeaken_left (hc : R .law) {b : Bool} {A : S.Ty} {Q₀ Q : Assn I (A :: Γ)}
    {F : CAssn T Γ} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) {r : CTm T (A :: Γ) l .reg}
    (hQ : Q₀.Entails Q) (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.exhale A Q r) ((liftA T (Q₀.subst e)).star F) ε)) :
    CDerOn Sg 𝓔 Ax R
      (.eqReg b L (.exhale A Q r) (.exhale A Q₀ r) ((liftA T (Q₀.subst e)).star F)) :=
  .law hc (Ty := fun _ => False) (.exhaleWeaken e r hQ hd) (fun _ h => h.elim) h
    (h.exhale_weaken hS hI hE hE' e F hQ fun _ _ hw => hw)

/-- The law `exhale-weaken` with the typing of the right side only. -/
theorem CDerOn.exhaleWeaken_right (hc : R .law) {b : Bool} {A : S.Ty} {Q₀ Q : Assn I (A :: Γ)}
    {F : CAssn T Γ} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) {r : CTm T (A :: Γ) l .reg}
    (hQ : Q₀.Entails Q) (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.exhale A Q₀ r) ((liftA T (Q₀.subst e)).star F) ε)) :
    CDerOn Sg 𝓔 Ax R
      (.eqReg b L (.exhale A Q r) (.exhale A Q₀ r) ((liftA T (Q₀.subst e)).star F)) :=
  .law hc (Ty := fun _ => False) (.exhaleWeaken e r hQ hd) (fun _ h => h.elim)
    (h.exhale_widen hS hI hE hE' hQ hd) h

end Laws

/-! ### The η rules of `∧`, `⊤` and `0` -/

section Eta

variable {R : CRule → Prop} {μ : Mode} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- **(S7), ∧-η, from right to left**: `t : M₁ ∧ M₂` gives `⟨π₁ t, π₂ t⟩ : M₁ ∧ M₂`, by the rules. -/
theorem CDerOn.and_eta_inv (h₁ : R .fst) (h₂ : R .snd) (h₃ : R .pair)
    {t : CTm T Γ l (.lab (.prod k k'))} {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t (.prod M₁ M₂))) :
    CDerOn Sg 𝓔 Ax R (.lab μ L (.pair (.fst t) (.snd t)) (.prod M₁ M₂)) :=
  .pair h₃ _ (.fst h₁ _ h) (.snd h₂ _ h)

/-- **(S7), ⊤-η, from left to right**: `⊤` has the type of a term of type `⊤`. -/
theorem CDerOn.top_eta (hc : R .top) (M : LTyR T.parts Γ .top) :
    CDerOn Sg 𝓔 Ax R (.lab μ L .top M) := by
  cases M
  exact .top hc _

variable (hS : ∀ c, c.isGen = true → R c)

include hS

/-- **(S7), 0-η, both ways**: with a value of type `0`, every region has every type at every
effect: no environment has a value for it. -/
theorem CDerOn.zero_eta (u : Tm S .pure Γ .zero) (r : CTm T Γ l .reg) (P : CAssn T Γ)
    (ε : 𝓔.E Γ) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .of_bot hS fun γ _ _ => (T.parts.val u γ).elim

/-- The rule 0-η with no typing. -/
theorem CDerOn.zeroEta_left (hc : R .zeroEta) {b : Bool} (u : Tm S .pure Γ .zero)
    (r r' : CTm T Γ l .reg) (P : CAssn T Γ) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P) :=
  .zeroEta hc u (CDerOn.zero_eta hS u r P 𝓔.one) (CDerOn.zero_eta hS u r' P 𝓔.one)

omit hS in
/-- The rule ∧-η with the typing of the right side only. -/
theorem CDerOn.andEta_right (hc : R .andEta) (h₁ : R .fst) (h₂ : R .snd) (h₃ : R .pair)
    {b : Bool} {t : CTm T Γ l (.lab (.prod k k'))} {M : LTyR T.parts Γ (.prod k k')}
    (h : CDerOn Sg 𝓔 Ax R (.lab .part L t M)) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L (.pair (.fst t) (.snd t)) t M) := by
  cases M with
  | prod M₁ M₂ => exact .andEta hc (h.and_eta_inv h₁ h₂ h₃) h

omit hS in
/-- The rule ⊤-η with the typing of the left side only. -/
theorem CDerOn.topEta_left (hc : R .topEta) (ht : R .top) {b : Bool} {t : CTm T Γ l (.lab .top)}
    {M : LTyR T.parts Γ .top} (h : CDerOn Sg 𝓔 Ax R (.lab .part L t M)) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L t .top M) :=
  .topEta hc h (CDerOn.top_eta ht M)

end Eta

end Ref

end SSA
