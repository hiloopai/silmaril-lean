module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaInv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaInv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaInv.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

theorem LTyRD16.ren_ren {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) : {l : S.LTy} →
    (L : LTyRD16 I Γ l) → (L.ren ρ).ren ρ' = L.ren (ρ.comp ρ') :=
  @LTyRD16.proof_ren_ren 𝔸 _ _ S W _ I Γ Δ Θ ρ ρ'

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CTmD16.ren_ren {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTmD16 T Γ l P) (ρ : Ren Γ Δ)
    (ρ' : Ren Δ Θ) : (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ') :=
  CTmD16.proof_ren_ren t ρ ρ'

theorem CEffAlgD16.ren_ren {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (ε : 𝓔.E Γ) :
    𝓔.ren ρ' (𝓔.ren ρ ε) = 𝓔.ren (ρ.comp ρ') ε :=
  CEffAlgD16.proof_ren_ren ρ ρ' ε

theorem CEffAlgD16.wk_eq_ren {A : S.Ty} (ε : 𝓔.E Γ) : 𝓔.wk (A := A) ε = 𝓔.ren Ren.wk ε :=
  CEffAlgD16.proof_wk_eq_ren ε

/-! ### `∃` under binders -/

/-- `∃` after a renaming.  A derivation in `Δ'` of a judgement of `Δ` renamed by `ι`, where the
variables of `Δ'` are those of `Δ` and one more, `y`: the judgement at `∃y`. -/
theorem CDerOnD16.exReg_ren {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Δ Δ' : Ctx S}
    {Y : S.Ty} (ι : Ren Δ Δ') (π : Ren Δ' (Y :: Δ)) (hιπ : ι.comp π = Ren.wk) {μ : Mode}
    {l : S.LTy} {L : LTyRD16 T.parts Δ l} {r : CTmD16 T Δ l .reg} {Q : CAssnD16 T Δ'} {ε : 𝓔.E Δ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ (L.ren ι) (r.ren ι) Q (𝓔.ren ι ε))) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L r (Q.ren π).ex ε) :=
  CDerOnD16.proof_exReg_ren hq hx hE hE' ι π hιπ h

theorem ModelD16.renEnv_swap₁ {A Y : S.Ty} (δ : I.env (Y :: A :: Γ)) :
    I.renEnv Ren.swap₁ δ = ((δ.1.1, δ.2), δ.1.2) :=
  ModelD16.proof_renEnv_swap₁ δ

theorem ModelD16.renEnv_swap₂ {A B Y : S.Ty} (δ : I.env (Y :: B :: A :: Γ)) :
    I.renEnv Ren.swap₂ δ = (((δ.1.1.1, δ.2), δ.1.1.2), δ.1.2) :=
  ModelD16.proof_renEnv_swap₂ δ

/-- `∃` at a variable under one binder. -/
theorem CDerOnD16.exReg_under {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {A Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T (A :: Γ) l .reg}
    {Q : CAssnD16 T (A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren Ren.wk.lift) Q (𝓔.wk (𝓔.wk ε)))) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r Q.exUnder (𝓔.wk ε)) :=
  CDerOnD16.proof_exReg_under hq hx hE hE' h

/-- `∃` at a variable under two binders. -/
theorem CDerOnD16.exReg_under₂ {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {A B Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T (B :: A :: Γ) l .reg}
    {Q : CAssnD16 T (B :: A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk.wk.wk (r.ren Ren.wk.lift.lift) Q (𝓔.wk (𝓔.wk (𝓔.wk ε))))) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk.wk r Q.exUnder₂ (𝓔.wk (𝓔.wk ε))) :=
  CDerOnD16.proof_exReg_under₂ hq hx hE hE' h

/-- The value of a weakened term. -/
theorem ModelD16.val_wk' {A B : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) (b : I.ty B) :
    I.val (v.ren Ren.wk) ((γ, b) : I.env (B :: Γ)) = I.val v γ :=
  ModelD16.proof_val_wk' v γ b

/-! ### The rule of each former

One step of a derivation whose rule is not structural, at a term with a given former, is the rule
of that former: its premises are in `X`. -/

section Step

variable {X : CJudgD16 T 𝓔 → Prop} {c : CRuleD16} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem CStepD16.stoup_inv (hc : c.isStr = false) {M : LTyRD16 T.parts Γ l}
    (h : CStepD16 Sg 𝓔 Ax X c (.lab μ L .stoup M)) : M = L := by
  cases h with
  | stoup => rfl
  | _ => exact absurd hc (by decide)

theorem CStepD16.fst_inv (hc : c.isStr = false) {k k' : S.LTy} {t : CTmD16 T Γ l (.lab (.prod k k'))}
    {M : LTyRD16 T.parts Γ k} (h : CStepD16 Sg 𝓔 Ax X c (.lab μ L (.fst t) M)) :
    ∃ M₂ : LTyRD16 T.parts Γ k', X (.lab μ L t (.prod M M₂)) := by
  cases h with
  | fst μ h => exact ⟨_, h⟩
  | _ => exact absurd hc (by decide)

theorem CStepD16.snd_inv (hc : c.isStr = false) {k k' : S.LTy} {t : CTmD16 T Γ l (.lab (.prod k k'))}
    {M : LTyRD16 T.parts Γ k'} (h : CStepD16 Sg 𝓔 Ax X c (.lab μ L (.snd t) M)) :
    ∃ M₁ : LTyRD16 T.parts Γ k, X (.lab μ L t (.prod M₁ M)) := by
  cases h with
  | snd μ h => exact ⟨_, h⟩
  | _ => exact absurd hc (by decide)

theorem CStepD16.pair_inv (hc : c.isStr = false) {k k' : S.LTy} {t : CTmD16 T Γ l (.lab k)}
    {s : CTmD16 T Γ l (.lab k')} {M : LTyRD16 T.parts Γ (.prod k k')}
    (h : CStepD16 Sg 𝓔 Ax X c (.lab μ L (.pair t s) M)) :
    ∃ M₁ M₂, M = .prod M₁ M₂ ∧ X (.lab μ L t M₁) ∧ X (.lab μ L s M₂) := by
  cases h with
  | pair μ h h' => exact ⟨_, _, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

/-- `⇒-intro` -/
theorem CStepD16.lam_inv (hc : c.isStr = false) {A : S.Ty} {r : CTmD16 T (A :: Γ) l .reg}
    {M : LTyRD16 T.parts Γ (.arr A)} (h : CStepD16 Sg 𝓔 Ax X c (.lab μ L (.lam r) M)) :
    ∃ (P : CAssnD16 T (A :: Γ)) (ε : 𝓔.E (A :: Γ)),
      M = .arr A P (𝓔.fx ε) ∧ X (.reg μ L.wk r P ε) := by
  cases h with
  | lam μ h => exact ⟨_, _, rfl, h⟩
  | _ => exact absurd hc (by decide)

/-- `fix`: the rule of the partial mode, or that of the total mode. -/
theorem CStepD16.fix_inv (hc : c.isStr = false) {k k' : S.LTy} {s : CTmD16 T Γ l (.lab k)}
    {t : CTmD16 T Γ (.prod k k') (.lab k')} {M : LTyRD16 T.parts Γ k'}
    (h : CStepD16 Sg 𝓔 Ax X c (.lab μ L (.fix s t) M)) :
    (μ = .part ∧ ∃ K : LTyRD16 T.parts Γ k, X (.lab .part L s K) ∧ X (.lab .part (.prod K M) t M)) ∨
    (μ = .tot ∧ ∃ (O : S.Ty) (K : LTyRD16 T.parts Γ k) (M₀ : LTyRD16 T.parts (O :: Γ) k')
        (ρ : T.parts.ty O → T.parts.ty O → Prop)
        (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)),
      WellFounded ρ ∧ M = M₀.ex ∧ X (.lab .tot L s K) ∧
        X (.lab .tot (.prod K.wk (M₀.lower ρ hρ)) t.wk M₀)) :=
  CStepD16.proof_fix_inv hc h

/-- `stoup-let`, for a label term. -/
theorem CStepD16.sletLab_inv (hc : c.isStr = false) {k k' : S.LTy} {t : CTmD16 T Γ l (.lab k)}
    {s : CTmD16 T Γ k (.lab k')} {K : LTyRD16 T.parts Γ k'}
    (h : CStepD16 Sg 𝓔 Ax X c (.lab μ L (.slet t s) K)) :
    ∃ M : LTyRD16 T.parts Γ k, X (.lab μ L t M) ∧ X (.lab μ M s K) := by
  cases h with
  | sletLab μ h h' => exact ⟨_, h, h'⟩
  | _ => exact absurd hc (by decide)

/-- `jump` -/
theorem CStepD16.app_inv (hc : c.isStr = false) {A : S.Ty} {t : CTmD16 T Γ l (.lab (.arr A))}
    {v : Tm S .pure Γ A} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.app t v) P ε)) :
    ∃ (P' : CAssnD16 T (A :: Γ)) (φ : Fx),
      P = P'.subst v ∧ φ.le (𝓔.fx ε) ∧ X (.lab μ L t (.arr A P' φ)) :=
  CStepD16.proof_app_inv hc h

theorem CStepD16.let_inv (hc : c.isStr = false) {A : S.Ty} {v : Tm S .pure Γ A}
    {r : CTmD16 T (A :: Γ) l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.let_ v r) P ε)) :
    X (.reg μ L.wk r (P.wk.and (AssnD16.eqTop v)) (𝓔.wk ε)) :=
  CStepD16.proof_let_inv hc h

theorem CStepD16.letpair_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (B :: A :: Γ) l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.letpair v r) P ε)) :
    X (.reg μ L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v)) (𝓔.wk (𝓔.wk ε))) :=
  CStepD16.proof_letpair_inv hc h

theorem CStepD16.case_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTmD16 T (A :: Γ) l .reg} {r₂ : CTmD16 T (B :: Γ) l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.case v r₁ r₂) P ε)) :
    ∃ ε₁ ε₂ : 𝓔.E Γ, ε = 𝓔.join ε₁ ε₂ ∧
      X (.reg μ L.wk r₁ (P.wk.and (AssnD16.inlTop v)) (𝓔.wk ε₁)) ∧
      X (.reg μ L.wk r₂ (P.wk.and (AssnD16.inrTop v)) (𝓔.wk ε₂)) :=
  CStepD16.proof_case_inv hc h

theorem CStepD16.abort_inv (hc : c.isStr = false) {v : Tm S .pure Γ .zero} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.abort v) P ε)) : ε = 𝓔.one := by
  cases h with
  | abort μ v => rfl
  | _ => exact absurd hc (by decide)

/-- `stoup-let`, for a region. -/
theorem CStepD16.sletReg_inv (hc : c.isStr = false) {k : S.LTy} {t : CTmD16 T Γ l (.lab k)}
    {r : CTmD16 T Γ k .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.slet t r) P ε)) :
    ∃ M : LTyRD16 T.parts Γ k, X (.lab μ L t M) ∧ X (.reg μ M r P ε) :=
  CStepD16.proof_sletReg_inv hc h

/-- `op`: the precondition is `Pre_f[v, e] ∗ F`, and the rest has the type `Post_f[v, e, x] ∗ F`;
for an action that returns fresh names the rest may also have `x # Γ`. -/
theorem CStepD16.op_inv (hc : c.isStr = false) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : CTmD16 T (S.etrg f :: Γ) l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.op f v r) P ε)) :
    ∃ (e : Tm S .pure Γ (Sg.sp f).G) (F : CAssnD16 T Γ) (ε₀ : 𝓔.E Γ),
      P = (liftAD16 T ((Sg.sp f).preAt v e)).star F ∧ ε = 𝓔.seq (𝓔.act f v) ε₀ ∧
      (X (.reg μ L.wk r ((liftAD16 T ((Sg.sp f).postAt v e)).star F.wk) (𝓔.wk ε₀)) ∨
        (Sg.fresh f ∧ X (.reg μ L.wk r
          (((liftAD16 T ((Sg.sp f).postAt v e)).star F.wk).and AssnD16.fresh) (𝓔.wk ε₀)))) :=
  CStepD16.proof_op_inv hc h

theorem CStepD16.observe_inv (hc : c.isStr = false) {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
    {r : CTmD16 T (A :: Γ) l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.observe A Q r) P ε)) :
    ∃ (e : Tm S .pure Γ A) (F : CAssnD16 T Γ) (ε₀ : 𝓔.E Γ),
      P = (liftAD16 T (Q.subst e)).star F ∧ ε = 𝓔.seq 𝓔.observe ε₀ ∧
      (∀ γ, (P.sat γ).Nonempty → (Q.fam γ).Functional) ∧
      X (.reg μ L.wk r (((liftAD16 T (Q.subst e)).star F).wk.and (AssnD16.eqTop e)) (𝓔.wk ε₀)) := by
  cases h with
  | observe μ e hf h => exact ⟨e, _, _, rfl, rfl, hf, h⟩
  | _ => exact absurd hc (by decide)

/-- `fork`: the rule of the partial mode, or that of the total mode.  The child is typed with a
pure assertion `Φ` that the precondition `P'` of the judgement entails. -/
theorem CStepD16.fork_inv (hc : c.isStr = false) {P Q : FmlInD16 T Γ} {c' : CTmD16 T Γ (.arr .unit) .reg}
    {r : CTmD16 T (.base T.tid :: Γ) l .reg} {P' : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.fork P Q c' r) P' ε)) :
    ∃ (F Φ : CAssnD16 T Γ) (φ : Fx) (εc ε₀ : 𝓔.E Γ),
      P' = P.assn.star F ∧ ε = 𝓔.seq 𝓔.fork (𝓔.par εc ε₀) ∧ Φ.IsPure ∧ P'.Entails Φ ∧
      (∀ γ, (P'.sat γ).Nonempty → Precise T.sem (P.at γ)) ∧
      X (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε₀)) ∧
      ((μ = .part ∧ X (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c'
          (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc)) ∨
        (μ = .tot ∧ (∀ γ, (P'.sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p) ∧
          X (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c'
            (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))) :=
  CStepD16.proof_fork_inv hc h

/-- `join`: the rule of the partial mode, or that of the total mode. -/
theorem CStepD16.join_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.tid)}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.join v r) P ε)) :
    ∃ (Q : FmlInD16 T Γ) (F : CAssnD16 T Γ) (ε₀ : 𝓔.E Γ), ε = 𝓔.seq (𝓔.joinT v) ε₀ ∧
      ((μ = .part ∧ P = (handleD16 v Q).star F ∧ X (.reg .part L r (Q.assn.star F) ε₀)) ∨
        (μ = .tot ∧ ∃ (m : WithTop ℕ) (O : Finset ℕ), Below Q.lv m O ∧
          P = ((obsAD16 T Γ m O).star (handleD16 v Q)).star F ∧
          X (.reg .tot L r (((obsAD16 T Γ m O).star Q.assn).star F) ε₀))) :=
  CStepD16.proof_join_inv hc h

theorem CStepD16.detach_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.tid)}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.detach v r) P ε)) :
    ∃ (Q : FmlInD16 T Γ) (F : CAssnD16 T Γ) (ε₀ : 𝓔.E Γ),
      P = (handleD16 v Q).star F ∧ ε = 𝓔.seq (𝓔.detach v) ε₀ ∧
      (∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) ∧ X (.reg μ L r F ε₀) := by
  cases h with
  | detach μ he h => exact ⟨_, _, _, rfl, rfl, he, h⟩
  | _ => exact absurd hc (by decide)

theorem CStepD16.newlock_inv (hc : c.isStr = false) {Rl : FmlInD16 T Γ}
    {r : CTmD16 T (.base T.lck :: Γ) l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.newlock Rl r) P ε)) :
    ∃ (F : CAssnD16 T Γ) (ε₀ : 𝓔.E Γ), P = Rl.assn.star F ∧ ε = 𝓔.seq 𝓔.newlock ε₀ ∧
      (∀ γ, (P.sat γ).Nonempty → Precise T.sem (Rl.at γ)) ∧
      (μ = .tot → ∀ γ, (P.sat γ).Nonempty → ∀ p ∈ T.sem (Rl.at γ), NoHeld p) ∧
      X (.reg μ L.wk r ((lockAD16 1 one_pos (le_refl 1) (.var .z) Rl.wk).star F.wk) (𝓔.wk ε₀)) := by
  cases h with
  | newlock μ hR hH h => exact ⟨_, _, rfl, rfl, hR, hH, h⟩
  | _ => exact absurd hc (by decide)

/-- `acquire`: the rule for a share of the lock, or the rule for the whole lock, whose effect is
`⟨acquire1(v)⟩`. -/
theorem CStepD16.acquire_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.acquire v r) P ε)) :
    ∃ (Rl : FmlInD16 T Γ) (F : CAssnD16 T Γ) (m : WithTop ℕ) (O : Finset ℕ) (ε₀ : 𝓔.E Γ)
        (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1),
      (μ = .tot → Below Rl.lv m O) ∧
      P = ((obsAD16 T Γ m O).star (lockAD16 x hx hx' v Rl)).star F ∧
      X (.reg μ L r ((((obsAD16 T Γ m (insert Rl.lv O)).star Rl.assn).star
        (heldAD16 x hx hx' v Rl)).star F) ε₀) ∧
      (ε = 𝓔.seq (𝓔.acquire v) ε₀ ∨ (x = 1 ∧ ε = 𝓔.seq (𝓔.acquire1 v) ε₀)) :=
  CStepD16.proof_acquire_inv hc h

theorem CStepD16.release_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.release v r) P ε)) :
    ∃ (Rl : FmlInD16 T Γ) (F : CAssnD16 T Γ) (m : WithTop ℕ) (O : Finset ℕ) (ε₀ : 𝓔.E Γ)
        (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1),
      P = (((obsAD16 T Γ m O).star Rl.assn).star (heldAD16 x hx hx' v Rl)).star F ∧
      ε = 𝓔.seq (𝓔.release v) ε₀ ∧ (μ = .tot → ∀ γ, ∀ p ∈ T.sem (Rl.at γ), NoHeld p) ∧
      X (.reg μ L r (((obsAD16 T Γ m (O.erase Rl.lv)).star (lockAD16 x hx hx' v Rl)).star F) ε₀) := by
  cases h with
  | release μ hH h => exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hH, h⟩
  | _ => exact absurd hc (by decide)

theorem CStepD16.destroy_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CStepD16 Sg 𝓔 Ax X c (.reg μ L (.destroy v r) P ε)) :
    ∃ (Rl : FmlInD16 T Γ) (F : CAssnD16 T Γ) (ε₀ : 𝓔.E Γ),
      P = (lockAD16 1 one_pos (le_refl 1) v Rl).star F ∧ ε = 𝓔.seq (𝓔.destroy v) ε₀ ∧
      X (.reg μ L r (Rl.assn.star F) ε₀) := by
  cases h with
  | destroy μ h => exact ⟨_, _, _, rfl, rfl, h⟩
  | _ => exact absurd hc (by decide)

end Step

/-! ### The formers whose rule can be inverted -/

section Invert

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}

theorem GenRegD16.let_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (v : Tm S .pure Γ A) (r : CTmD16 T (A :: Γ) l .reg), t = .let_ v r →
      CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r (P.wk.and (AssnD16.eqTop v)) (𝓔.wk ε)) :=
  @GenRegD16.proof_let_inv_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hS hE hE' h

theorem GenRegD16.letpair_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) (r : CTmD16 T (B :: A :: Γ) l .reg),
      t = .letpair v r →
      CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v)) (𝓔.wk (𝓔.wk ε))) :=
  @GenRegD16.proof_letpair_inv_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hS hE hE' h

theorem GenRegD16.case_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (r₁ : CTmD16 T (A :: Γ) l .reg)
      (r₂ : CTmD16 T (B :: Γ) l .reg), t = .case v r₁ r₂ →
      CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r₁ (P.wk.and (AssnD16.inlTop v)) (𝓔.wk ε)) ∧
      CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r₂ (P.wk.and (AssnD16.inrTop v)) (𝓔.wk ε)) :=
  @GenRegD16.proof_case_inv_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hS hE hE' h

theorem GenRegD16.app_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (t₀ : CTmD16 T Γ l (.lab (.arr A))) (v : Tm S .pure Γ A), t = .app t₀ v →
      P.Entails .bot ∨ ∃ (P' : CAssnD16 T (A :: Γ)) (φ : Fx),
        P.Entails (P'.subst v) ∧ φ.le (𝓔.fx ε) ∧ CDerOnD16 Sg 𝓔 Ax R (.lab μ L t₀ (.arr A P' φ)) :=
  @GenRegD16.proof_app_inv_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε hS h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S6), `let`**: the rule can be inverted.  With a set of rules that has those of the block
and not `ro-inv`, `Γ | k : L ⊢ let x = v; r : P ! ε` gives `Γ, x | k : L ⊢ r : P ∧ x = v ! ε`. -/
theorem CDerOnD16.let_inv {A : S.Ty} {v : Tm S .pure Γ A} {r : CTmD16 T (A :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r (P.wk.and (AssnD16.eqTop v)) (𝓔.wk ε)) :=
  GenRegD16.let_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r rfl

/-- **(S6), `let (x, y) = v`**: the rule can be inverted. -/
theorem CDerOnD16.letpair_inv {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (B :: A :: Γ) l .reg} (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.letpair v r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v)) (𝓔.wk (𝓔.wk ε))) :=
  GenRegD16.letpair_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r rfl

/-- **(S6), `case`**: the rule can be inverted, with the effect of the whole on both branches. -/
theorem CDerOnD16.case_inv {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)} {r₁ : CTmD16 T (A :: Γ) l .reg}
    {r₂ : CTmD16 T (B :: Γ) l .reg} (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.case v r₁ r₂) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r₁ (P.wk.and (AssnD16.inlTop v)) (𝓔.wk ε)) ∧
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk r₂ (P.wk.and (AssnD16.inrTop v)) (𝓔.wk ε)) :=
  GenRegD16.case_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r₁ r₂ rfl

/-- **(S6), `jump`**: if `Γ | k : L ⊢ t v : P ! ε` then `P` entails `⊥`, or `t` has a type
`(x : A) ⇒ P' ! φ` with `P ⊢ P'[v/x]` and the predicates of `ε` among those of `φ`. -/
theorem CDerOnD16.app_inv {A : S.Ty} {t₀ : CTmD16 T Γ l (.lab (.arr A))} {v : Tm S .pure Γ A}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.app t₀ v) P ε)) :
    P.Entails .bot ∨ ∃ (P' : CAssnD16 T (A :: Γ)) (φ : Fx),
      P.Entails (P'.subst v) ∧ φ.le (𝓔.fx ε) ∧ CDerOnD16 Sg 𝓔 Ax R (.lab μ L t₀ (.arr A P' φ)) :=
  GenRegD16.app_inv_aux hS (h.gen_reg hS hI hE hE') t₀ v rfl

end Invert

/-! ### An instance: `stoup-β` preserves typing -/

section Beta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}

theorem GenRegD16.slet_beta_aux {R' : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R')
    (hsub : ∀ b c, R b c → R' b c) (hI : ¬ R false .roInv)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {k : S.LTy} (t₀ : CTmD16 T Γ l (.lab k)) (r : CTmD16 T Γ k .reg), t = .slet t₀ r →
      CDerOnD16 Sg 𝓔 Ax R' (.reg μ L (r.ssubst t₀) P ε) :=
  @GenRegD16.proof_slet_beta_aux 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R μ l L t P ε R' H hsub hI h

/-- `stoup-β` preserves typing, from left to right ((S7), one case), for a derivation without
`ro-inv` and `eq-effect`, **with its conclusion in a set of rules**:
`Γ | k : L ⊢ let k' = t; r : P ! ε` with the rules `R` gives `Γ | k : L ⊢ r[t/k'] : P ! ε` with
the rules `R'`, which have those of `R` and are rules for (S4).  At each leaf of the block `t`
has a type `Mᵢ` and `r` has the type `Pᵢ` in the stoup `k' : Mᵢ`, and (S4) gives `r[t/k'] : Pᵢ`;
the block is then repeated. -/
theorem CDerOnD16.slet_beta_on {R' : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R')
    (hsub : ∀ b c, R b c → R' b c) (hS : ∀ c, c.isGen = true → R false c)
    (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {k : S.LTy}
    {t₀ : CTmD16 T Γ l (.lab k)} {r : CTmD16 T Γ k .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.slet t₀ r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R' (.reg μ L (r.ssubst t₀) P ε) :=
  GenRegD16.slet_beta_aux H hsub hI (h.gen_reg hS hI hE hE') t₀ r rfl

/-- `stoup-β` preserves typing, from left to right ((S7), one case), for a derivation without
`ro-inv`: `Γ | k : L ⊢ let k' = t; r : P ! ε` gives `Γ | k : L ⊢ r[t/k'] : P ! ε`, with all the
rules, where the laws are closed under substitution. -/
theorem CDerOnD16.slet_beta (hlaw : CLawD16.SubstClosed 𝓔 Ax) (hS : ∀ c, c.isGen = true → R false c)
    (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {k : S.LTy}
    {t₀ : CTmD16 T Γ l (.lab k)} {r : CTmD16 T Γ k .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.slet t₀ r) P ε)) :
    CDerD16 Sg 𝓔 Ax (.reg μ L (r.ssubst t₀) P ε) :=
  (h.slet_beta_on (.all hlaw) (fun _ _ _ => trivial) hS hI hE hE').toCDer

end Beta

end Ref

end SSA
