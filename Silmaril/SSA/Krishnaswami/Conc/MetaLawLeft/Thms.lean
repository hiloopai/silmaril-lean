module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawLeft.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaLawLeft

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawLeft.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- A functional family has one witness in a state: `P[e/x] ∗ F` and `P[e₀/x] ∗ F₀` of one state give
`e = e₀`. -/
theorem val_eq_of_functional {A : S.Ty} {P : Assn I (A :: Γ)} (hf : ∀ γ, (P.fam γ).Functional)
    {e e₀ : Tm S .pure Γ A} {F F₀ : CAssn T Γ} {γ : I.env Γ} {w : LPart 𝔸 W T.Fml}
    (h : w ∈ ((liftA T (P.subst e)).star F).sat γ)
    (h₀ : w ∈ ((liftA T (P.subst e₀)).star F₀).sat γ) : T.parts.val e γ = T.parts.val e₀ γ :=
  proof_val_eq_of_functional hf h h₀

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.observe_beta_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (e : Tm S .pure Γ A)
      (P' : CAssn T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftA T (Q.subst e)).star .top) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ e) P' ε) :=
  @GenReg.proof_observe_beta_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS hE hE' h

theorem GenReg.new_discard_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (r : CTm T Γ l .reg) (P' : CAssn T Γ), t = .new r.wk → P'.Entails P →
      CDerOn Sg 𝓔 Ax R (.reg μ L r P' ε) :=
  GenReg.proof_new_discard_aux hS h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S7), `observe`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε` and `P ⊢ Q[e/x] ∗ ⊤` give
`Γ | k : L ⊢ r[e/x] : P ! ε`. -/
theorem CDerOn.observe_beta {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) l .reg}
    (e : Tm S .pure Γ A) (hQ : P.Entails ((liftA T (Q.subst e)).star .top))
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.observe A Q r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ e) P ε) :=
  GenReg.observe_beta_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r e P rfl (fun _ _ hw => hw) hQ

/-- **(S7), `new-discard`**: `Γ | k : L ⊢ new a. r : P ! ε`, for `r` without `a`, gives
`Γ | k : L ⊢ r : P ! ε`. -/
theorem CDerOn.new_discard {r : CTm T Γ l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.new r.wk) P ε)) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  GenReg.new_discard_aux hS (h.gen_reg hS hI hE hE') r P rfl fun _ _ hw => hw

/-- The law `observe` with the typing of the left side only. -/
theorem CDerOn.observeLaw_left (hc : R .law) {b : Bool} {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hf : ∀ γ, (Q.fam γ).Functional)
    (hQ : P.Entails ((liftA T (Q.subst e)).star .top))
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.observe A Q r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.observe A Q r) (r.subst₁ e) P) :=
  .law hc (Ty := fun _ => False) (.observe e r hf hQ) (fun _ h => h.elim) h
    (h.observe_beta hS hI hE hE' e hQ)

/-- The law `new-discard` with the typing of the left side only. -/
theorem CDerOn.newDiscard_left (hc : R .law) {b : Bool} {r : CTm T Γ l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.new r.wk) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.new r.wk) r P) :=
  .law hc (Ty := fun _ => False) (.newDiscard r) (fun _ h => h.elim) h
    (h.new_discard hS hI hE hE')

end Laws

/-- A determinate family has one frame in a state. -/
theorem frame_eq_of_determinate {B : S.Ty} {Q : Assn I (B :: Γ)} {γ : I.env Γ}
    (hd : (Q.fam γ).Determinate) {b b' : I.ty B} {q q' f f' w : LPart 𝔸 W T.Fml}
    (hq : q ∈ (liftA T Q).sat (γ, b)) (hq' : q' ∈ (liftA T Q).sat (γ, b'))
    (hj : Join q f w) (hj' : Join q' f' w) : f = f' :=
  proof_frame_eq_of_determinate hd hq hq' hj hj'

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.exhale_frame_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {B : S.Ty} (Q : Assn I (B :: Γ)) (s : CTm T Γ l .reg) (P' : CAssn T Γ),
      t = .exhale B Q s.wk → P'.Entails P →
      CDerOn Sg 𝓔 Ax R (.reg μ L s (Assn.framesOf Q P') ε) :=
  @GenReg.proof_exhale_frame_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hF hS h

theorem GenReg.inhale_exhale_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (Q : Assn I (A :: Γ)) (Q' : Assn I (B :: A :: Γ)) (r : CTm T Γ l .reg)
      (P' : CAssn T Γ), t = .inhale A Q (.exhale B Q' r.wk.wk) →
      (∀ (δ : I.env (A :: Γ)) (p : W), p ∈ Q.sat δ → ∃ b : I.ty B, p ∈ Q'.sat (δ, b)) →
      P'.Entails P → CDerOn Sg 𝓔 Ax R (.reg μ L r (P'.and (Assn.availAt Q)) ε) :=
  @GenReg.proof_inhale_exhale_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hF hS hI hE hE' h

variable (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
  (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hF hS hI hE hE'

/-- `Γ | k : L ⊢ inhale x. Q; exhale Q; r : P ! ε` gives `Γ | k : L ⊢ r : P ∧ avail(Q) ! ε`: `r` is typed
at the states of `P` beside which some `Q(a)` is available. -/
theorem CDerOn.inhale_exhale_avail {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T Γ l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L r (P.and (Assn.availAt Q)) ε) :=
  GenReg.inhale_exhale_aux hF hS hI hE hE' (h.gen_reg hS hI hE hE') Q Q.wk r P rfl
    (fun _ _ hp => ⟨PUnit.unit, hp⟩) fun _ _ hw => hw

/-- **(S7), `inhale-exhale`**, where the order of effects depends on the assertion through its
environments: `Γ | k : L ⊢ inhale x. Q; exhale Q; r : P ! ε`, for `Q` available, gives
`Γ | k : L ⊢ r : P ! ε`. -/
theorem CDerOn.inhale_exhale {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T Γ l .reg}
    (hav : Q.Avail)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .conseq (hS _ rfl) _ (h.inhale_exhale_avail hF hS hI hE hE') fun γ f hf => ⟨hf, hav γ f.1.1⟩

/-- The law `inhale-exhale` with the typing of the left side only. -/
theorem CDerOn.inhaleExhale_left (hc : R .law) {b : Bool} {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T Γ l .reg} (hav : Q.Avail)
    (hd : ∀ δ : I.env (A :: Γ), ((Q.wk (A := .unit)).fam δ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) r P) :=
  .law hc (Ty := fun _ => False) (.inhaleExhale r hav hd) (fun _ h => h.elim) h
    (h.inhale_exhale hF hS hI hE hE' hav)

end Laws

section Laws

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.new_inhale_exhale_aux (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (Q : Assn I (A :: .base I.loc :: Γ)) (Q' : Assn I (B :: A :: .base I.loc :: Γ))
      (r : CTm T Γ l .reg) (P' : CAssn T Γ),
      t = .new (.inhale A Q (.exhale B Q' r.wk.wk.wk)) →
      (∀ (δ : I.env (A :: .base I.loc :: Γ)) (p : W), p ∈ Q.sat δ →
        ∃ b : I.ty B, p ∈ Q'.sat (δ, b)) →
      P'.Entails P → CDerOn Sg 𝓔 Ax R (.reg μ L r (P'.and (Assn.availNuAt Q)) ε) :=
  @GenReg.proof_new_inhale_exhale_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hF hS hI hE hE' h

variable (hF : 𝓔.LeEnv) (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
  (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hF hS hI hE hE'

/-- **(S7), `new-inhale-exhale`**, where the order of effects depends on the assertion through its
environments: `Γ | k : L ⊢ new a. inhale x. Q; exhale Q; r : P ! ε`, for `Q` available at a new name,
gives `Γ | k : L ⊢ r : P ! ε`. -/
theorem CDerOn.new_inhale_exhale {A : S.Ty} {Q : Assn I (A :: .base I.loc :: Γ)}
    {r : CTm T Γ l .reg} (hav : Q.AvailNu)
    (h : CDerOn Sg 𝓔 Ax R
      (.reg μ L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  .conseq (hS _ rfl) _ (GenReg.new_inhale_exhale_aux hF hS hI hE hE' (h.gen_reg hS hI hE hE') Q
    Q.wk r P rfl (fun _ _ hp => ⟨PUnit.unit, hp⟩) fun _ _ hw => hw)
    fun γ f hf => ⟨hf, fun x hx hx' => hav γ f.1.1 x hx hx'⟩

/-- The law `new-inhale-exhale` with the typing of the left side only. -/
theorem CDerOn.newInhaleExhale_left (hc : R .law) {b : Bool} {A : S.Ty}
    {Q : Assn I (A :: .base I.loc :: Γ)} {r : CTm T Γ l .reg} (hav : Q.AvailNu)
    (hd : ∀ δ : I.env (A :: .base I.loc :: Γ), ((Q.wk (A := .unit)).fam δ).Determinate)
    (h : CDerOn Sg 𝓔 Ax R
      (.reg .part L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) P ε)) :
    CDerOn Sg 𝓔 Ax R
      (.eqReg b L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) r P) :=
  .law hc (Ty := fun _ => False) (.newInhaleExhale r hav hd) (fun _ h => h.elim) h
    (h.new_inhale_exhale hF hS hI hE hE' hav)

end Laws

end Ref

end SSA
