module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawWeaken.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLawLeft.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaLawWeaken

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawWeaken.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

section Laws

variable {R : CRuleRev → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenRegRev.exhale_weaken_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q Q₀ : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (e : Tm S .pure Γ A)
      (F P' : CAssn T Γ), t = .exhale A Q r → Q₀.Entails Q → P'.Entails P →
      P'.Entails ((liftA T (Q₀.subst e)).star F) →
      CDerOnRev Sg 𝓔 Ax R (.reg μ L (.exhale A Q₀ r) P' ε) :=
  @GenRegRev.proof_exhale_weaken_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS h

theorem GenRegRev.exhale_widen_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q₀ Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (P' : CAssn T Γ),
      t = .exhale A Q₀ r → Q₀.Entails Q → (∀ γ, (Q.fam γ).Determinate) → P'.Entails P →
      CDerOnRev Sg 𝓔 Ax R (.reg μ L (.exhale A Q r) P' ε) :=
  @GenRegRev.proof_exhale_widen_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S7), `exhale-weaken`, from left to right**: `Γ | k : L ⊢ exhale x. Q; r : P ! ε` with
`P ⊢ Q₀[e/x] ∗ F` and `Q₀ ⊢ Q` gives `Γ | k : L ⊢ exhale x. Q₀; r : P ! ε`. -/
theorem CDerOnRev.exhale_weaken {A : S.Ty} {Q Q₀ : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg}
    (e : Tm S .pure Γ A) (F : CAssn T Γ) (hQ : Q₀.Entails Q)
    (hF : P.Entails ((liftA T (Q₀.subst e)).star F))
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.exhale A Q r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.exhale A Q₀ r) P ε) :=
  GenRegRev.exhale_weaken_aux hS (h.gen_reg hS hI hE hE') Q Q₀ r e F P rfl hQ (fun _ _ hw => hw) hF

/-- **(S7), `exhale-weaken`, from right to left**: `Γ | k : L ⊢ exhale x. Q₀; r : P ! ε` with
`Q₀ ⊢ Q` and `Q` determinate gives `Γ | k : L ⊢ exhale x. Q; r : P ! ε`. -/
theorem CDerOnRev.exhale_widen {A : S.Ty} {Q₀ Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg}
    (hQ : Q₀.Entails Q) (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.exhale A Q₀ r) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (.exhale A Q r) P ε) :=
  GenRegRev.exhale_widen_aux hS (h.gen_reg hS hI hE hE') Q₀ Q r P rfl hQ hd fun _ _ hw => hw

/-- The law `exhale-weaken` with the typing of the left side only. -/
theorem CDerOnRev.exhaleWeaken_left (hc : R .law) {b : Bool} {A : S.Ty} {Q₀ Q : Assn I (A :: Γ)}
    {F : CAssn T Γ} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) {r : CTm T (A :: Γ) l .reg}
    (hQ : Q₀.Entails Q) (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part L (.exhale A Q r) ((liftA T (Q₀.subst e)).star F) ε)) :
    CDerOnRev Sg 𝓔 Ax R
      (.eqReg b L (.exhale A Q r) (.exhale A Q₀ r) ((liftA T (Q₀.subst e)).star F)) :=
  .law hc (Ty := fun _ => False) (.exhaleWeaken e r hQ hd) (fun _ h => h.elim) h
    (h.exhale_weaken hS hI hE hE' e F hQ fun _ _ hw => hw)

/-- The law `exhale-weaken` with the typing of the right side only. -/
theorem CDerOnRev.exhaleWeaken_right (hc : R .law) {b : Bool} {A : S.Ty} {Q₀ Q : Assn I (A :: Γ)}
    {F : CAssn T Γ} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) {r : CTm T (A :: Γ) l .reg}
    (hQ : Q₀.Entails Q) (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part L (.exhale A Q₀ r) ((liftA T (Q₀.subst e)).star F) ε)) :
    CDerOnRev Sg 𝓔 Ax R
      (.eqReg b L (.exhale A Q r) (.exhale A Q₀ r) ((liftA T (Q₀.subst e)).star F)) :=
  .law hc (Ty := fun _ => False) (.exhaleWeaken e r hQ hd) (fun _ h => h.elim)
    (h.exhale_widen hS hI hE hE' hQ hd) h

end Laws

/-! ### The η rules of `∧`, `⊤` and `0` -/

section Eta

variable {R : CRuleRev → Prop} {μ : Mode} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- **(S7), ∧-η, from right to left**: `t : M₁ ∧ M₂` gives `⟨π₁ t, π₂ t⟩ : M₁ ∧ M₂`, by the rules. -/
theorem CDerOnRev.and_eta_inv (h₁ : R .fst) (h₂ : R .snd) (h₃ : R .pair)
    {t : CTm T Γ l (.lab (.prod k k'))} {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t (.prod M₁ M₂))) :
    CDerOnRev Sg 𝓔 Ax R (.lab μ L (.pair (.fst t) (.snd t)) (.prod M₁ M₂)) :=
  .pair h₃ _ (.fst h₁ _ h) (.snd h₂ _ h)

/-- **(S7), ⊤-η, from left to right**: `⊤` has the type of a term of type `⊤`. -/
theorem CDerOnRev.top_eta (hc : R .top) (M : LTyR T.parts Γ .top) :
    CDerOnRev Sg 𝓔 Ax R (.lab μ L .top M) := by
  cases M
  exact .top hc _

variable (hS : ∀ c, c.isGen = true → R c)

include hS

/-- **(S7), 0-η, both ways**: with a value of type `0`, every region has every type at every
effect: no environment has a value for it. -/
theorem CDerOnRev.zero_eta (u : Tm S .pure Γ .zero) (r : CTm T Γ l .reg) (P : CAssn T Γ)
    (ε : 𝓔.E Γ) : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .of_bot hS fun γ _ _ => (T.parts.val u γ).elim

/-- The rule 0-η with no typing. -/
theorem CDerOnRev.zeroEta_left (hc : R .zeroEta) {b : Bool} (u : Tm S .pure Γ .zero)
    (r r' : CTm T Γ l .reg) (P : CAssn T Γ) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b L r r' P) :=
  .zeroEta hc u (CDerOnRev.zero_eta hS u r P 𝓔.one) (CDerOnRev.zero_eta hS u r' P 𝓔.one)

omit hS in
/-- The rule ∧-η with the typing of the right side only. -/
theorem CDerOnRev.andEta_right (hc : R .andEta) (h₁ : R .fst) (h₂ : R .snd) (h₃ : R .pair)
    {b : Bool} {t : CTm T Γ l (.lab (.prod k k'))} {M : LTyR T.parts Γ (.prod k k')}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab .part L t M)) :
    CDerOnRev Sg 𝓔 Ax R (.eqLab b L (.pair (.fst t) (.snd t)) t M) := by
  cases M with
  | prod M₁ M₂ => exact .andEta hc (h.and_eta_inv h₁ h₂ h₃) h

omit hS in
/-- The rule ⊤-η with the typing of the left side only. -/
theorem CDerOnRev.topEta_left (hc : R .topEta) (ht : R .top) {b : Bool} {t : CTm T Γ l (.lab .top)}
    {M : LTyR T.parts Γ .top} (h : CDerOnRev Sg 𝓔 Ax R (.lab .part L t M)) :
    CDerOnRev Sg 𝓔 Ax R (.eqLab b L t .top M) :=
  .topEta hc h (CDerOnRev.top_eta ht M)

end Eta

end Ref

end SSA
