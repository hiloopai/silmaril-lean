module

public import Silmaril.SSA.Krishnaswami.Conc.MetaInv.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaInv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaInv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

theorem LTyR.ren_ren {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) : {l : S.LTy} →
    (L : LTyR I Γ l) → (L.ren ρ).ren ρ' = L.ren (ρ.comp ρ') :=
  @LTyR.proof_ren_ren 𝔸 _ _ S W _ I Γ Δ Θ ρ ρ'

theorem Subst.ofRen_comp {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (Subst.ofRen ρ).comp (Subst.ofRen ρ') = Subst.ofRen (ρ.comp ρ') :=
  Subst.proof_ofRen_comp ρ ρ'

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CTm.ren_ren {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTm T Γ l P) (ρ : Ren Γ Δ)
    (ρ' : Ren Δ Θ) : (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ') :=
  CTm.proof_ren_ren t ρ ρ'

theorem CEffAlg.ren_ren {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (ε : 𝓔.E Γ) :
    𝓔.ren ρ' (𝓔.ren ρ ε) = 𝓔.ren (ρ.comp ρ') ε :=
  CEffAlg.proof_ren_ren ρ ρ' ε

theorem CEffAlg.wk_eq_ren {A : S.Ty} (ε : 𝓔.E Γ) : 𝓔.wk (A := A) ε = 𝓔.ren Ren.wk ε :=
  CEffAlg.proof_wk_eq_ren ε

/-! ### `∃` under binders -/

/-- `∃` after a renaming.  A derivation in `Δ'` of a judgement of `Δ` renamed by `ι`, where the
variables of `Δ'` are those of `Δ` and one more, `y`: the judgement at `∃y`. -/
theorem CDerOn.exReg_ren {R : CRule → Prop} (hq : R .conseq) (hx : R .exReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {Δ Δ' : Ctx S}
    {Y : S.Ty} (ι : Ren Δ Δ') (π : Ren Δ' (Y :: Δ)) (hιπ : ι.comp π = Ren.wk) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Δ l} {r : CTm T Δ l .reg} {Q : CAssn T Δ'} {ε : 𝓔.E Δ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ (L.ren ι) (r.ren ι) Q (𝓔.ren ι ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L r (Q.ren π).ex ε) :=
  CDerOn.proof_exReg_ren hq hx hE hE' ι π hιπ h

theorem Model.renEnv_swap₁ {A Y : S.Ty} (δ : I.env (Y :: A :: Γ)) :
    I.renEnv Ren.swap₁ δ = ((δ.1.1, δ.2), δ.1.2) :=
  Model.proof_renEnv_swap₁ δ

theorem Model.renEnv_swap₂ {A B Y : S.Ty} (δ : I.env (Y :: B :: A :: Γ)) :
    I.renEnv Ren.swap₂ δ = (((δ.1.1.1, δ.2), δ.1.1.2), δ.1.2) :=
  Model.proof_renEnv_swap₂ δ

/-- `∃` at a variable under one binder. -/
theorem CDerOn.exReg_under {R : CRule → Prop} (hq : R .conseq) (hx : R .exReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {A Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T (A :: Γ) l .reg}
    {Q : CAssn T (A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren Ren.wk.lift) Q (𝓔.wk (𝓔.wk ε)))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk r Q.exUnder (𝓔.wk ε)) :=
  CDerOn.proof_exReg_under hq hx hE hE' h

/-- `∃` at a variable under two binders. -/
theorem CDerOn.exReg_under₂ {R : CRule → Prop} (hq : R .conseq) (hx : R .exReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {A B Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T (B :: A :: Γ) l .reg}
    {Q : CAssn T (B :: A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk.wk (r.ren Ren.wk.lift.lift) Q (𝓔.wk (𝓔.wk (𝓔.wk ε))))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r Q.exUnder₂ (𝓔.wk (𝓔.wk ε))) :=
  CDerOn.proof_exReg_under₂ hq hx hE hE' h

/-- The value of a weakened term. -/
theorem Model.val_wk' {A B : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) (b : I.ty B) :
    I.val (v.ren Ren.wk) ((γ, b) : I.env (B :: Γ)) = I.val v γ :=
  Model.proof_val_wk' v γ b

/-! ### The rule of each former

One step of a derivation whose rule is not structural, at a term with a given former, is the rule
of that former: its premises are in `X`. -/

section Step

variable {X : CJudg T 𝓔 → Prop} {c : CRule} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem CStep.stoup_inv (hc : c.isStr = false) {M : LTyR T.parts Γ l}
    (h : CStep Sg 𝓔 Ax X c (.lab μ L .stoup M)) : M = L := by
  cases h with
  | stoup => rfl
  | _ => exact absurd hc (by decide)

theorem CStep.fst_inv (hc : c.isStr = false) {k k' : S.LTy} {t : CTm T Γ l (.lab (.prod k k'))}
    {M : LTyR T.parts Γ k} (h : CStep Sg 𝓔 Ax X c (.lab μ L (.fst t) M)) :
    ∃ M₂ : LTyR T.parts Γ k', X (.lab μ L t (.prod M M₂)) := by
  cases h with
  | fst μ h => exact ⟨_, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.snd_inv (hc : c.isStr = false) {k k' : S.LTy} {t : CTm T Γ l (.lab (.prod k k'))}
    {M : LTyR T.parts Γ k'} (h : CStep Sg 𝓔 Ax X c (.lab μ L (.snd t) M)) :
    ∃ M₁ : LTyR T.parts Γ k, X (.lab μ L t (.prod M₁ M)) := by
  cases h with
  | snd μ h => exact ⟨_, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.pair_inv (hc : c.isStr = false) {k k' : S.LTy} {t : CTm T Γ l (.lab k)}
    {s : CTm T Γ l (.lab k')} {M : LTyR T.parts Γ (.prod k k')}
    (h : CStep Sg 𝓔 Ax X c (.lab μ L (.pair t s) M)) :
    ∃ M₁ M₂, M = .prod M₁ M₂ ∧ X (.lab μ L t M₁) ∧ X (.lab μ L s M₂) := by
  cases h with
  | pair μ h h' => exact ⟨_, _, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

/-- `⇒-intro` -/
theorem CStep.lam_inv (hc : c.isStr = false) {A : S.Ty} {r : CTm T (A :: Γ) l .reg}
    {M : LTyR T.parts Γ (.arr A)} (h : CStep Sg 𝓔 Ax X c (.lab μ L (.lam r) M)) :
    ∃ (P : CAssn T (A :: Γ)) (ε : 𝓔.E (A :: Γ)),
      M = .arr A P (𝓔.fx ε) ∧ X (.reg μ L.wk r P ε) := by
  cases h with
  | lam μ h => exact ⟨_, _, rfl, h⟩
  | _ => exact absurd hc (by decide)

/-- `fix`: the rule of the partial mode, or that of the total mode. -/
theorem CStep.fix_inv (hc : c.isStr = false) {k k' : S.LTy} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} {M : LTyR T.parts Γ k'}
    (h : CStep Sg 𝓔 Ax X c (.lab μ L (.fix s t) M)) :
    (μ = .part ∧ ∃ K : LTyR T.parts Γ k, X (.lab .part L s K) ∧ X (.lab .part (.prod K M) t M)) ∨
    (μ = .tot ∧ ∃ (O : S.Ty) (K : LTyR T.parts Γ k) (M₀ : LTyR T.parts (O :: Γ) k')
        (ρ : T.parts.ty O → T.parts.ty O → Prop)
        (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)),
      WellFounded ρ ∧ M = M₀.ex ∧ X (.lab .tot L s K) ∧
        X (.lab .tot (.prod K.wk (M₀.lower ρ hρ)) t.wk M₀)) :=
  CStep.proof_fix_inv hc h

/-- `stoup-let`, for a label term. -/
theorem CStep.sletLab_inv (hc : c.isStr = false) {k k' : S.LTy} {t : CTm T Γ l (.lab k)}
    {s : CTm T Γ k (.lab k')} {K : LTyR T.parts Γ k'}
    (h : CStep Sg 𝓔 Ax X c (.lab μ L (.slet t s) K)) :
    ∃ M : LTyR T.parts Γ k, X (.lab μ L t M) ∧ X (.lab μ M s K) := by
  cases h with
  | sletLab μ h h' => exact ⟨_, h, h'⟩
  | _ => exact absurd hc (by decide)

/-- `jump` -/
theorem CStep.app_inv (hc : c.isStr = false) {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))}
    {v : Tm S .pure Γ A} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.app t v) P ε)) :
    ∃ (P' : CAssn T (A :: Γ)) (φ : Fx),
      P = P'.subst v ∧ φ.le (𝓔.fx ε) ∧ X (.lab μ L t (.arr A P' φ)) :=
  CStep.proof_app_inv hc h

theorem CStep.let_inv (hc : c.isStr = false) {A : S.Ty} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.let_ v r) P ε)) :
    X (.reg μ L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) :=
  CStep.proof_let_inv hc h

theorem CStep.letpair_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.letpair v r) P ε)) :
    X (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) :=
  CStep.proof_letpair_inv hc h

theorem CStep.case_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.case v r₁ r₂) P ε)) :
    ∃ ε₁ ε₂ : 𝓔.E Γ, ε = 𝓔.join ε₁ ε₂ ∧
      X (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε₁)) ∧
      X (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε₂)) :=
  CStep.proof_case_inv hc h

theorem CStep.abort_inv (hc : c.isStr = false) {v : Tm S .pure Γ .zero} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CStep Sg 𝓔 Ax X c (.reg μ L (.abort v) P ε)) : ε = 𝓔.one := by
  cases h with
  | abort μ v => rfl
  | _ => exact absurd hc (by decide)

/-- `stoup-let`, for a region. -/
theorem CStep.sletReg_inv (hc : c.isStr = false) {k : S.LTy} {t : CTm T Γ l (.lab k)}
    {r : CTm T Γ k .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.slet t r) P ε)) :
    ∃ M : LTyR T.parts Γ k, X (.lab μ L t M) ∧ X (.reg μ M r P ε) :=
  CStep.proof_sletReg_inv hc h

/-- `op`: the precondition is `Pre_f[v, e] ∗ F`, and the rest has the type `Post_f[v, e, x] ∗ F`;
for an action that returns fresh names the rest may also have `x # Γ`. -/
theorem CStep.op_inv (hc : c.isStr = false) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : CTm T (S.etrg f :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.op f v r) P ε)) :
    ∃ (e : Tm S .pure Γ (Sg.sp f).G) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ),
      P = (liftA T ((Sg.sp f).preAt v e)).star F ∧ ε = 𝓔.seq (𝓔.act f v) ε₀ ∧
      (X (.reg μ L.wk r ((liftA T ((Sg.sp f).postAt v e)).star F.wk) (𝓔.wk ε₀)) ∨
        (Sg.fresh f ∧ X (.reg μ L.wk r
          (((liftA T ((Sg.sp f).postAt v e)).star F.wk).and Assn.fresh) (𝓔.wk ε₀)))) :=
  CStep.proof_op_inv hc h

/-- `inhale`; in the total mode the assertion is available. -/
theorem CStep.inhale_inv (hc : c.isStr = false) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.inhale A Q r) P ε)) :
    ∃ ε₀ : 𝓔.E Γ, ε = 𝓔.seq 𝓔.inhale ε₀ ∧ (μ = .tot → Q.Avail) ∧
      X (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε₀)) :=
  CStep.proof_inhale_inv hc h

theorem CStep.exhale_inv (hc : c.isStr = false) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.exhale A Q r) P ε)) :
    ∃ (e : Tm S .pure Γ A) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ),
      P = (liftA T (Q.subst e)).star F ∧ ε = 𝓔.seq 𝓔.exhale ε₀ ∧
      (∀ γ, (Q.fam γ).Determinate) ∧
      X (.reg μ L.wk r (F.wk.and (Assn.eqTop e)) (𝓔.wk ε₀)) := by
  cases h with
  | exhale μ e hd h => exact ⟨e, _, _, rfl, rfl, hd, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.observe_inv (hc : c.isStr = false) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.observe A Q r) P ε)) :
    ∃ (e : Tm S .pure Γ A) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ),
      P = (liftA T (Q.subst e)).star F ∧ ε = 𝓔.seq 𝓔.observe ε₀ ∧
      (∀ γ, (Q.fam γ).Functional) ∧
      X (.reg μ L.wk r (((liftA T (Q.subst e)).star F).wk.and (Assn.eqTop e)) (𝓔.wk ε₀)) := by
  cases h with
  | observe μ e hf h => exact ⟨e, _, _, rfl, rfl, hf, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.new_inv (hc : c.isStr = false) {r : CTm T (.base I.loc :: Γ) l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CStep Sg 𝓔 Ax X c (.reg μ L (.new r) P ε)) :
    ∃ ε₀ : 𝓔.E Γ, ε = 𝓔.seq 𝓔.new ε₀ ∧ X (.reg μ L.wk r (P.wk.and Assn.fresh) (𝓔.wk ε₀)) := by
  cases h with
  | new μ h => exact ⟨_, rfl, h⟩
  | _ => exact absurd hc (by decide)

/-- `fork`: the rule of the partial mode, or that of the total mode. -/
theorem CStep.fork_inv (hc : c.isStr = false) {P Q : FmlIn T Γ} {c' : CTm T Γ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) l .reg} {P' : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.fork P Q c' r) P' ε)) :
    ∃ (F : CAssn T Γ) (φ : Fx) (εc ε₀ : 𝓔.E Γ),
      P' = P.assn.star F ∧ ε = 𝓔.seq 𝓔.fork (𝓔.par εc ε₀) ∧ (∀ γ, Precise T.sem (P.at γ)) ∧
      X (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε₀)) ∧
      ((μ = .part ∧ X (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c'
          ((obsA T Γ Q.lv ∅).star P.assn) εc)) ∨
        (μ = .tot ∧ (∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p) ∧
          X (.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c'
            ((obsA T Γ Q.lv ∅).star P.assn) εc))) :=
  CStep.proof_fork_inv hc h

/-- `join`: the rule of the partial mode, or that of the total mode. -/
theorem CStep.join_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.join v r) P ε)) :
    ∃ (Q : FmlIn T Γ) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ), ε = 𝓔.seq (𝓔.joinT v) ε₀ ∧
      ((μ = .part ∧ P = (handle v Q).star F ∧ X (.reg .part L r (Q.assn.star F) ε₀)) ∨
        (μ = .tot ∧ ∃ (m : WithTop ℕ) (O : Finset ℕ), Below Q.lv m O ∧
          P = ((obsA T Γ m O).star (handle v Q)).star F ∧
          X (.reg .tot L r (((obsA T Γ m O).star Q.assn).star F) ε₀))) :=
  CStep.proof_join_inv hc h

theorem CStep.detach_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.detach v r) P ε)) :
    ∃ (Q : FmlIn T Γ) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ),
      P = (handle v Q).star F ∧ ε = 𝓔.seq (𝓔.detach v) ε₀ ∧
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) ∧ X (.reg μ L r F ε₀) := by
  cases h with
  | detach μ he h => exact ⟨_, _, _, rfl, rfl, he, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.newlock_inv (hc : c.isStr = false) {Rl : FmlIn T Γ}
    {r : CTm T (.base T.lck :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.newlock Rl r) P ε)) :
    ∃ (F : CAssn T Γ) (ε₀ : 𝓔.E Γ), P = Rl.assn.star F ∧ ε = 𝓔.seq 𝓔.newlock ε₀ ∧
      (∀ γ, Precise T.sem (Rl.at γ)) ∧ (μ = .tot → ∀ γ, ∀ p ∈ T.sem (Rl.at γ), NoHeld p) ∧
      X (.reg μ L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) Rl.wk).star F.wk) (𝓔.wk ε₀)) := by
  cases h with
  | newlock μ hR hH h => exact ⟨_, _, rfl, rfl, hR, hH, h⟩
  | _ => exact absurd hc (by decide)

/-- `acquire`: the rule for a share of the lock, or the rule for the whole lock, whose effect is
`⟨acquire1(v)⟩`. -/
theorem CStep.acquire_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.acquire v r) P ε)) :
    ∃ (Rl : FmlIn T Γ) (F : CAssn T Γ) (m : WithTop ℕ) (O : Finset ℕ) (ε₀ : 𝓔.E Γ)
        (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1),
      (μ = .tot → Below Rl.lv m O) ∧
      P = ((obsA T Γ m O).star (lockA x hx hx' v Rl)).star F ∧
      X (.reg μ L r ((((obsA T Γ m (insert Rl.lv O)).star Rl.assn).star
        (heldA x hx hx' v Rl)).star F) ε₀) ∧
      (ε = 𝓔.seq (𝓔.acquire v) ε₀ ∨ (x = 1 ∧ ε = 𝓔.seq (𝓔.acquire1 v) ε₀)) :=
  CStep.proof_acquire_inv hc h

theorem CStep.release_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.release v r) P ε)) :
    ∃ (Rl : FmlIn T Γ) (F : CAssn T Γ) (m : WithTop ℕ) (O : Finset ℕ) (ε₀ : 𝓔.E Γ)
        (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1),
      P = (((obsA T Γ m O).star Rl.assn).star (heldA x hx hx' v Rl)).star F ∧
      ε = 𝓔.seq (𝓔.release v) ε₀ ∧ (μ = .tot → ∀ γ, ∀ p ∈ T.sem (Rl.at γ), NoHeld p) ∧
      X (.reg μ L r (((obsA T Γ m (O.erase Rl.lv)).star (lockA x hx hx' v Rl)).star F) ε₀) := by
  cases h with
  | release μ hH h => exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hH, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.destroy_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.destroy v r) P ε)) :
    ∃ (Rl : FmlIn T Γ) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ),
      P = (lockA 1 one_pos (le_refl 1) v Rl).star F ∧ ε = 𝓔.seq (𝓔.destroy v) ε₀ ∧
      X (.reg μ L r (Rl.assn.star F) ε₀) := by
  cases h with
  | destroy μ h => exact ⟨_, _, _, rfl, rfl, h⟩
  | _ => exact absurd hc (by decide)

end Step

/-! ### The formers whose rule can be inverted -/

section Invert

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.let_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (v : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg), t = .let_ v r →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) :=
  @GenReg.proof_let_inv_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hS hE hE' h

theorem GenReg.letpair_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) (r : CTm T (B :: A :: Γ) l .reg),
      t = .letpair v r →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) :=
  @GenReg.proof_letpair_inv_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hS hE hE' h

theorem GenReg.case_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (r₁ : CTm T (A :: Γ) l .reg)
      (r₂ : CTm T (B :: Γ) l .reg), t = .case v r₁ r₂ →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε)) ∧
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε)) :=
  @GenReg.proof_case_inv_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hS hE hE' h

theorem GenReg.app_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (t₀ : CTm T Γ l (.lab (.arr A))) (v : Tm S .pure Γ A), t = .app t₀ v →
      P.Entails .bot ∨ ∃ (P' : CAssn T (A :: Γ)) (φ : Fx),
        P.Entails (P'.subst v) ∧ φ.le (𝓔.fx ε) ∧ CDerOn Sg 𝓔 Ax R (.lab μ L t₀ (.arr A P' φ)) :=
  @GenReg.proof_app_inv_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hS h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S6), `let`**: the rule can be inverted.  With a set of rules that has those of the block
and not `ro-inv`, `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ, x | k : L ⊢ r : P ∧ x = v ! ε`. -/
theorem CDerOn.let_inv {A : S.Ty} {v : Tm S .pure Γ A} {r : CTm T (A :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) :=
  GenReg.let_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r rfl

/-- **(S6), `let (x, y) = v`**: the rule can be inverted. -/
theorem CDerOn.letpair_inv {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg} (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair v r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) :=
  GenReg.letpair_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r rfl

/-- **(S6), `case`**: the rule can be inverted, with the effect of the whole on both branches. -/
theorem CDerOn.case_inv {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)} {r₁ : CTm T (A :: Γ) l .reg}
    {r₂ : CTm T (B :: Γ) l .reg} (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.case v r₁ r₂) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε)) ∧
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε)) :=
  GenReg.case_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r₁ r₂ rfl

/-- **(S6), `jump`**: if `Γ | k : L ⊢ t v : P ! ε` then `P` entails `⊥`, or `t` has a type
`(x : A) ⇒ P' ! φ` with `P ⊢ P'[v/x]` and the predicates of `ε` among those of `φ`. -/
theorem CDerOn.app_inv {A : S.Ty} {t₀ : CTm T Γ l (.lab (.arr A))} {v : Tm S .pure Γ A}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.app t₀ v) P ε)) :
    P.Entails .bot ∨ ∃ (P' : CAssn T (A :: Γ)) (φ : Fx),
      P.Entails (P'.subst v) ∧ φ.le (𝓔.fx ε) ∧ CDerOn Sg 𝓔 Ax R (.lab μ L t₀ (.arr A P' φ)) :=
  GenReg.app_inv_aux hS (h.gen_reg hS hI hE hE') t₀ v rfl

end Invert

/-! ### An instance: `stoup-β` preserves typing -/

section Beta

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.slet_beta_aux (hlaw : CLaw.SubstClosed 𝓔 Ax) (hI : ¬ R .roInv)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {k : S.LTy} (t₀ : CTm T Γ l (.lab k)) (r : CTm T Γ k .reg), t = .slet t₀ r →
      CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t₀) P ε) :=
  @GenReg.proof_slet_beta_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hlaw hI h

/-- `stoup-β` preserves typing, from left to right ((S7), one case), for a derivation without
`ro-inv`: `Γ | k : L ⊢ let k' = t; r : P ! ε` gives `Γ | k : L ⊢ r[t/k'] : P ! ε`.  At each leaf
of the block `t` has a type `Mᵢ` and `r` has the type `Pᵢ` in the stoup `k' : Mᵢ`, and (S4) gives
`r[t/k'] : Pᵢ`; the block is then repeated. -/
theorem CDerOn.slet_beta (hlaw : CLaw.SubstClosed 𝓔 Ax) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {k : S.LTy}
    {t₀ : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.slet t₀ r) P ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t₀) P ε) :=
  GenReg.slet_beta_aux hlaw hI (h.gen_reg hS hI hE hE') t₀ r rfl

end Beta

end Ref

end SSA
