module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaInv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaInv.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem Graded.CDerOn.proof_exReg_ren {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Δ Δ' : Ctx S} {ζ : Comp Δ}
    {Y : S.Ty} {ζ' : Comp Δ'} (ι : MRen ζ ζ') (π : MRen ζ' (ζ.g (A := Y)))
    (hιπ : ι.comp π = MRen.wkG) {μ : Mode}
    {l : S.LTy} {L : LTyRD16 T.parts Δ l} {r : CTm9BA T Δ ζ l .reg} {Q : CAssnD16 T Δ'} {ε : 𝓔.E Δ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ (L.ren ι.all) (r.ren ι) Q (𝓔.ren ι.all ε))) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r (Q.ren π.all).ex ε) := by
  have h' : Graded.CDerOn Sg 𝓔 Ax R (.reg μ ((L.ren ι.all).ren π.all) ((r.ren ι).ren π) (Q.ren π.all)
      (𝓔.ren π.all (𝓔.ren ι.all ε))) := h.ren_typing hq hE hE' trivial π
  have hall : ι.all.comp π.all = Ren.wk := congrArg MRen.all hιπ
  rw [LTyRD16.ren_ren, CTm9BA.ren_ren, 𝓔.ren_ren, hιπ, hall, ← LTyRD16.wk_eq_ren, ← 𝓔.wk_eq_ren] at h'
  exact .exReg hx _ h'

theorem Graded.CDerOn.proof_exReg_under {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {A Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T (A :: Γ) ξ.c l .reg}
    {Q : CAssnD16 T (A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren MRen.wkG.liftC) Q (𝓔.wk (𝓔.wk ε)))) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk r Q.exUnder (𝓔.wk ε)) := by
  have e : Q.exUnder = (Q.ren Ren.swap₁).ex := congrArg AssnD16.ex (AssnD16.ext fun δ => by
    show Q.sat ((δ.1.1, δ.2), δ.1.2) = Q.sat (T.parts.renEnv Ren.swap₁ δ)
    rw [ModelD16.renEnv_swap₁])
  rw [e]
  refine Graded.CDerOn.proof_exReg_ren hq hx hE hE' MRen.wkG.liftC MRen.swap₁ ?_ ?_
  · refine MRen.ext' ?_ ?_ <;>
      · funext B x
        cases x <;> rfl
  · have eL : (L.wk (A := Y)).wk (A := A) = (L.wk (A := A)).ren Ren.wk.lift := by
      rw [LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren, LTyRD16.ren_ren, LTyRD16.ren_ren]
      rfl
    have eε : 𝓔.wk (A := A) (𝓔.wk (A := Y) ε) = 𝓔.ren Ren.wk.lift (𝓔.wk (A := A) ε) := by
      rw [𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.wk_eq_ren, 𝓔.ren_ren, 𝓔.ren_ren]
      rfl
    rw [MRen.liftC_all, MRen.wkG_all, ← eL, ← eε]
    exact h

theorem Graded.CDerOn.proof_exReg_under₂ {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {A B Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    {Q : CAssnD16 T (B :: A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R
      (.reg μ L.wk.wk.wk (r.ren MRen.wkG.liftC.liftC) Q (𝓔.wk (𝓔.wk (𝓔.wk ε))))) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r Q.exUnder₂ (𝓔.wk (𝓔.wk ε))) := by
  have e : Q.exUnder₂ = (Q.ren Ren.swap₂).ex := congrArg AssnD16.ex (AssnD16.ext fun δ => by
    show Q.sat (((δ.1.1.1, δ.2), δ.1.1.2), δ.1.2) = Q.sat (T.parts.renEnv Ren.swap₂ δ)
    rw [ModelD16.renEnv_swap₂])
  rw [e]
  refine Graded.CDerOn.proof_exReg_ren hq hx hE hE' MRen.wkG.liftC.liftC MRen.swap₂ ?_ ?_
  · refine MRen.ext' ?_ ?_ <;>
      · funext C x
        rcases x with _ | (_ | x) <;> rfl
  · have eL : ((L.wk (A := Y)).wk (A := A)).wk (A := B) =
        ((L.wk (A := A)).wk (A := B)).ren Ren.wk.lift.lift := by
      simp only [LTyRD16.wk_eq_ren, LTyRD16.ren_ren]
      rfl
    have eε : 𝓔.wk (A := B) (𝓔.wk (A := A) (𝓔.wk (A := Y) ε)) =
        𝓔.ren Ren.wk.lift.lift (𝓔.wk (A := B) (𝓔.wk (A := A) ε)) := by
      simp only [𝓔.wk_eq_ren, 𝓔.ren_ren]
      rfl
    rw [MRen.liftC_all, MRen.liftC_all, MRen.wkG_all, ← eL, ← eε]
    exact h

section Step

variable {X : Graded.CJudg T 𝓔 → Prop} {c : CRuleD16} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem Graded.CStep.proof_fix_inv (hc : c.isStr = false) {k k' : S.LTy} {s : CTm9BA T Γ ξ l (.lab k)}
    {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} {M : LTyRD16 T.parts Γ k'}
    (h : Graded.CStep Sg 𝓔 Ax X c (.lab μ L (.fix s t) M)) :
    (μ = .part ∧ ∃ K : LTyRD16 T.parts Γ k, X (.lab .part L s K) ∧ X (.lab .part (.prod K M) t M)) ∨
    (μ = .tot ∧ ∃ (O : S.Ty) (K : LTyRD16 T.parts Γ k) (M₀ : LTyRD16 T.parts (O :: Γ) k')
        (ρ : T.parts.ty O → T.parts.ty O → Prop)
        (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)),
      WellFounded ρ ∧ M = M₀.ex ∧ X (.lab .tot L s K) ∧
        X (.lab .tot (.prod K.wk (M₀.lower ρ hρ)) t.wkG M₀)) := by
  cases h with
  | fix h h' => exact .inl ⟨rfl, _, h, h'⟩
  | fixTotal ρ hρ hwf h h' => exact .inr ⟨rfl, _, _, _, ρ, hρ, hwf, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_app_inv (hc : c.isStr = false) {A : S.Ty} {t : CTm9BA T Γ ξ l (.lab (.arr A))}
    {v : Tm S .pure ξ.ctx A} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.app t v) P ε)) :
    ∃ (P' : CAssnD16 T (A :: Γ)) (φ : Fx),
      P = P'.subst v.lg ∧ φ.le (𝓔.fx ε) ∧ X (.lab μ L t (.arr A P' φ)) := by
  cases h with
  | app μ h v hφ => exact ⟨_, _, rfl, hφ, h⟩
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_let_inv (hc : c.isStr = false) {A : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r : CTm9BA T (A :: Γ) ξ.c l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.let_ v r) P ε)) :
    X (.reg μ L.wk r (P.wk.and (AssnD16.eqTop v.lg)) (𝓔.wk ε)) := by
  cases h with
  | let_ μ h => exact h
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_letpair_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.letpair v r) P ε)) :
    X (.reg μ L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v.lg)) (𝓔.wk (𝓔.wk ε))) := by
  cases h with
  | letpair μ h => exact h
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_case_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.case v r₁ r₂) P ε)) :
    ∃ ε₁ ε₂ : 𝓔.E Γ, ε = 𝓔.join ε₁ ε₂ ∧
      X (.reg μ L.wk r₁ (P.wk.and (AssnD16.inlTop v.lg)) (𝓔.wk ε₁)) ∧
      X (.reg μ L.wk r₂ (P.wk.and (AssnD16.inrTop v.lg)) (𝓔.wk ε₂)) := by
  cases h with
  | case μ h h' => exact ⟨_, _, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_sletReg_inv (hc : c.isStr = false) {k : S.LTy} {t : CTm9BA T Γ ξ l (.lab k)}
    {r : CTm9BA T Γ ξ k .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.slet t r) P ε)) :
    ∃ M : LTyRD16 T.parts Γ k, X (.lab μ L t M) ∧ X (.reg μ M r P ε) := by
  cases h with
  | sletReg μ h h' => exact ⟨_, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_op_inv (hc : c.isStr = false) {f : S.EOp} {v : Tm S .pure ξ.ctx (S.esrc f)}
    {r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.op f v r) P ε)) :
    ∃ (e : Tm S .pure Γ (Sg.sp f).G) (F : CAssnD16 T Γ) (ε₀ : 𝓔.E Γ),
      P = (liftAD16 T ((Sg.sp f).preAt v.lg e)).star F ∧ ε = 𝓔.seq (𝓔.act f v.lg) ε₀ ∧
      (X (.reg μ L.wk r ((liftAD16 T ((Sg.sp f).postAt v.lg e)).star F.wk) (𝓔.wk ε₀)) ∨
        (Sg.fresh f ∧ X (.reg μ L.wk r
          (((liftAD16 T ((Sg.sp f).postAt v.lg e)).star F.wk).and AssnD16.fresh) (𝓔.wk ε₀)))) := by
  cases h with
  | op μ v e h => exact ⟨e, _, _, rfl, rfl, .inl h⟩
  | opFresh μ v e hf h => exact ⟨e, _, _, rfl, rfl, .inr ⟨hf, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_fork_inv (hc : c.isStr = false) {P Q : FmlInD16 T Γ} {c' : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {P' : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.fork P Q c' r) P' ε)) :
    ∃ (F Φ : CAssnD16 T Γ) (φ : Fx) (εc ε₀ : 𝓔.E Γ),
      P' = P.assn.star F ∧ ε = 𝓔.seq 𝓔.fork (𝓔.par εc ε₀) ∧ Φ.IsPure ∧ P'.Entails Φ ∧
      (∀ γ, (P'.sat γ).Nonempty → Precise T.sem (P.at γ)) ∧
      X (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε₀)) ∧
      ((μ = .part ∧ X (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c'
          (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc)) ∨
        (μ = .tot ∧ (∀ γ, (P'.sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p) ∧
          X (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c'
            (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))) := by
  cases h with
  | fork hΦ hent hP h h' => exact ⟨_, _, _, _, _, rfl, rfl, hΦ, hent, hP, h', .inl ⟨rfl, h⟩⟩
  | forkTotal hΦ hent hP hH h h' =>
    exact ⟨_, _, _, _, _, rfl, rfl, hΦ, hent, hP, h', .inr ⟨rfl, hH, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_join_inv (hc : c.isStr = false) {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.join v r) P ε)) :
    ∃ (Q : FmlInD16 T Γ) (F : CAssnD16 T Γ) (ε₀ : 𝓔.E Γ), ε = 𝓔.seq (𝓔.joinT v.lg) ε₀ ∧
      ((μ = .part ∧ P = (handleD16 v.lg Q).star F ∧ X (.reg .part L r (Q.assn.star F) ε₀)) ∨
        (μ = .tot ∧ ∃ (m : WithTop ℕ) (O : Finset ℕ), Below Q.lv m O ∧
          P = ((obsAD16 T Γ m O).star (handleD16 v.lg Q)).star F ∧
          X (.reg .tot L r (((obsAD16 T Γ m O).star Q.assn).star F) ε₀))) := by
  cases h with
  | join h => exact ⟨_, _, _, rfl, .inl ⟨rfl, rfl, h⟩⟩
  | joinTotal hb h => exact ⟨_, _, _, rfl, .inr ⟨rfl, _, _, hb, rfl, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem Graded.CStep.proof_acquire_inv (hc : c.isStr = false) {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CStep Sg 𝓔 Ax X c (.reg μ L (.acquire v r) P ε)) :
    ∃ (Rl : FmlInD16 T Γ) (F : CAssnD16 T Γ) (m : WithTop ℕ) (O : Finset ℕ) (ε₀ : 𝓔.E Γ)
        (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1),
      (μ = .tot → Below Rl.lv m O) ∧
      P = ((obsAD16 T Γ m O).star (lockAD16 x hx hx' v.lg Rl)).star F ∧
      X (.reg μ L r ((((obsAD16 T Γ m (insert Rl.lv O)).star Rl.assn).star
        (heldAD16 x hx hx' v.lg Rl)).star F) ε₀) ∧
      (ε = 𝓔.seq (𝓔.acquire v.lg) ε₀ ∨ (x = 1 ∧ ε = 𝓔.seq (𝓔.acquire1 v.lg) ε₀)) := by
  cases h with
  | acquire μ hb h => exact ⟨_, _, _, _, _, _, _, _, hb, rfl, h, .inl rfl⟩
  | acquire1 μ hb h => exact ⟨_, _, _, _, _, 1, one_pos, le_refl 1, hb, rfl, h, .inr ⟨rfl, rfl⟩⟩
  | _ => exact absurd hc (by decide)

end Step

section Invert

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}

theorem Graded.GenReg.proof_let_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (v : Tm S .pure ξ.ctx A) (r : CTm9BA T (A :: Γ) ξ.c l .reg), t = .let_ v r →
      Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (P.wk.and (AssnD16.eqTop v.lg)) (𝓔.wk ε)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A v r ht
    subst ht
    exact (Graded.CStep.proof_let_inv hc hs).block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
      (𝓔.le_conseq (Graded.CEffAlg.le_wk hle) fun _ _ hw => hw.1)
  | or _ _ hP ih₁ ih₂ =>
    intro A v r ht
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ v r ht) (ih₂ v r ht))
      fun γ _ hw => (hP γ.1 hw.1).imp (fun h => ⟨h, hw.2⟩) fun h => ⟨h, hw.2⟩
  | ex _ hP ih =>
    intro A v r ht
    subst ht
    exact .conseq (hS _ rfl) _
      (Graded.CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE'
        (ih v (r.ren MRen.wkG.liftC) (CTm9BA.wkG_let_ v r)))
      fun γ w hw => by
        obtain ⟨y, hy⟩ := hP γ.1 hw.1
        exact ⟨y, hy, (hw.2 : γ.2 = _).trans (T.parts.val_lg_wkG v γ.1 y).symm⟩
  | bot hP =>
    intro A v r _
    exact .of_bot hS fun γ _ hw => hP γ.1 hw.1

theorem Graded.GenReg.proof_letpair_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure ξ.ctx (.prod A B)) (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg),
      t = .letpair v r →
      Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v.lg)) (𝓔.wk (𝓔.wk ε))) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A B v r ht
    subst ht
    exact (Graded.CStep.proof_letpair_inv hc hs).block_reg hS hμ hL.wk.wk
      (fun γ _ hw => ⟨hP γ.1.1 hw.1, hw.2⟩)
      (𝓔.le_conseq (Graded.CEffAlg.le_wk (Graded.CEffAlg.le_wk hle)) fun _ _ hw => hw.1)
  | or _ _ hP ih₁ ih₂ =>
    intro A B v r ht
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ v r ht) (ih₂ v r ht))
      fun γ _ hw => (hP γ.1.1 hw.1).imp (fun h => ⟨h, hw.2⟩) fun h => ⟨h, hw.2⟩
  | ex _ hP ih =>
    intro A B v r ht
    subst ht
    exact .conseq (hS _ rfl) _
      (Graded.CDerOn.proof_exReg_under₂ (hS _ rfl) (hS _ rfl) hE hE'
        (ih v (r.ren MRen.wkG.liftC.liftC) (CTm9BA.wkG_letpair v r)))
      fun γ w hw => by
        obtain ⟨y, hy⟩ := hP γ.1.1 hw.1
        exact ⟨y, hy, (T.parts.val_lg_wkG v γ.1.1 y).trans hw.2⟩
  | bot hP =>
    intro A B v r _
    exact .of_bot hS fun γ _ hw => hP γ.1.1 hw.1

theorem Graded.GenReg.proof_case_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure ξ.ctx (.sum A B)) (r₁ : CTm9BA T (A :: Γ) ξ.c l .reg)
      (r₂ : CTm9BA T (B :: Γ) ξ.c l .reg), t = .case v r₁ r₂ →
      Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk r₁ (P.wk.and (AssnD16.inlTop v.lg)) (𝓔.wk ε)) ∧
      Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk r₂ (P.wk.and (AssnD16.inrTop v.lg)) (𝓔.wk ε)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A B v r₁ r₂ ht
    subst ht
    obtain ⟨ε₁, ε₂, rfl, h₁, h₂⟩ := Graded.CStep.proof_case_inv hc hs
    exact ⟨h₁.block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
        (𝓔.le_conseq (Graded.CEffAlg.le_wk (𝓔.le_trans (𝓔.le_join_left _ _ _) hle)) fun _ _ hw => hw.1),
      h₂.block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
        (𝓔.le_conseq (Graded.CEffAlg.le_wk (𝓔.le_trans (𝓔.le_join_right _ _ _) hle))
          fun _ _ hw => hw.1)⟩
  | or _ _ hP ih₁ ih₂ =>
    intro A B v r₁ r₂ ht
    exact ⟨.conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ v r₁ r₂ ht).1 (ih₂ v r₁ r₂ ht).1)
        fun γ _ hw => (hP γ.1 hw.1).imp (fun h => ⟨h, hw.2⟩) fun h => ⟨h, hw.2⟩,
      .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ v r₁ r₂ ht).2 (ih₂ v r₁ r₂ ht).2)
        fun γ _ hw => (hP γ.1 hw.1).imp (fun h => ⟨h, hw.2⟩) fun h => ⟨h, hw.2⟩⟩
  | ex _ hP ih =>
    intro A B v r₁ r₂ ht
    subst ht
    have h' := ih v (r₁.ren MRen.wkG.liftC) (r₂.ren MRen.wkG.liftC) (CTm9BA.wkG_case v r₁ r₂)
    exact ⟨.conseq (hS _ rfl) _ (Graded.CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE' h'.1)
        fun γ w hw => by
          obtain ⟨y, hy⟩ := hP γ.1 hw.1
          exact ⟨y, hy, (T.parts.val_lg_wkG v γ.1 y).trans hw.2⟩,
      .conseq (hS _ rfl) _ (Graded.CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE' h'.2)
        fun γ w hw => by
          obtain ⟨y, hy⟩ := hP γ.1 hw.1
          exact ⟨y, hy, (T.parts.val_lg_wkG v γ.1 y).trans hw.2⟩⟩
  | bot hP =>
    intro A B v r₁ r₂ _
    exact ⟨.of_bot hS fun γ _ hw => hP γ.1 hw.1, .of_bot hS fun γ _ hw => hP γ.1 hw.1⟩

theorem Graded.GenReg.proof_app_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (t₀ : CTm9BA T Γ ξ l (.lab (.arr A))) (v : Tm S .pure ξ.ctx A), t = .app t₀ v →
      P.Entails .bot ∨ ∃ (P' : CAssnD16 T (A :: Γ)) (φ : Fx),
        P.Entails (P'.subst v.lg) ∧ φ.le (𝓔.fx ε) ∧ Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t₀ (.arr A P' φ)) :=
            by
  induction h with
  | @rule Γ ξ l μ μ₀ L L₀ r P P₀ ε ε₀ c hR hc hs hμ hL hP hle =>
    intro A t₀ v ht
    subst ht
    obtain ⟨P', φ, rfl, hφ, h₀⟩ := Graded.CStep.proof_app_inv hc hs
    exact .inr ⟨P', φ, hP, hφ.trans (𝓔.fx_le hle), h₀.block_lab hS hμ hL (SubDD16.refl _)⟩
  | or _ _ hP ih₁ ih₂ =>
    intro A t₀ v ht
    rcases ih₁ t₀ v ht with b₁ | ⟨P₁, φ₁, e₁, hφ₁, h₁⟩
    · rcases ih₂ t₀ v ht with b₂ | ⟨P₂, φ₂, e₂, hφ₂, h₂⟩
      · exact .inl fun γ _ hw => (hP γ hw).elim (fun h => b₁ γ h) fun h => b₂ γ h
      · exact .inr ⟨P₂, φ₂, fun γ _ hw => (hP γ hw).elim (fun h => (b₁ γ h).elim) fun h => e₂ γ h,
          hφ₂, h₂⟩
    · rcases ih₂ t₀ v ht with b₂ | ⟨P₂, φ₂, e₂, hφ₂, h₂⟩
      · exact .inr ⟨P₁, φ₁, fun γ _ hw => (hP γ hw).elim (fun h => e₁ γ h) fun h => (b₂ γ h).elim,
          hφ₁, h₁⟩
      · exact .inr ⟨P₁.or P₂, φ₁.both φ₂,
          fun γ _ hw => (hP γ hw).imp (fun h => e₁ γ h) fun h => e₂ γ h,
          ⟨fun e => ⟨hφ₁.1 e, hφ₂.1 e⟩, fun e => ⟨hφ₁.2.1 e, hφ₂.2.1 e⟩,
            fun e => ⟨hφ₁.2.2 e, hφ₂.2.2 e⟩⟩, .meet (hS _ rfl) _ h₁ h₂⟩
  | ex _ hP ih =>
    intro A t₀ v ht
    subst ht
    rcases ih t₀.wkG v (CTm9BA.wkG_app t₀ v) with b | ⟨P', φ, e, hφ, h₀⟩
    · exact .inl fun γ _ hw => by
        obtain ⟨y, hy⟩ := hP γ hw
        exact b (γ, y) hy
    · rw [𝓔.fx_wk_eq] at hφ
      refine .inr ⟨P'.exUnder, φ, fun γ w hw => ?_, hφ, .exLab (hS _ rfl) _ h₀⟩
      obtain ⟨y, hy⟩ := hP γ hw
      have h' := e (γ, y) hy
      refine ⟨y, ?_⟩
      show w ∈ P'.sat ((γ, y), T.parts.val v.lg γ)
      rw [← T.parts.val_lg_wkG v γ y]
      exact h'
  | bot hP =>
    intro A t₀ v _
    exact .inl hP

end Invert

section Beta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}

theorem Graded.GenReg.proof_slet_beta_aux {R' : Bool → CRuleD16 → Prop} (H : Graded.StoupRules Sg 𝓔 Ax R')
    (hsub : ∀ b c, R b c → R' b c) (hI : ¬ R false .roInv)
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {k : S.LTy} (t₀ : CTm9BA T Γ ξ l (.lab k)) (r : CTm9BA T Γ ξ k .reg), t = .slet t₀ r →
      Graded.CDerOn Sg 𝓔 Ax R' (.reg μ L (r.ssubst t₀) P ε) := by
  have g := H.gen
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro k t₀ r ht
    subst ht
    obtain ⟨M, h₁, h₂⟩ := Graded.CStep.proof_sletReg_inv hc hs
    have h' := Graded.CDerOn.ssubstOn_reg_of_noRoInv H hsub hI h₂ (Mode.Below.refl _) (h₁.mono hsub)
    exact .subEffectReg (g _ rfl) _ (.conseq (g _ rfl) _
      (.narrowReg (g _ rfl) _ (h'.toMode_reg (g _ rfl) hμ) hL) hP) hle
  | or _ _ hP ih₁ ih₂ =>
    intro k t₀ r ht
    exact .conseq (g _ rfl) _ (.or (g _ rfl) _ (ih₁ t₀ r ht) (ih₂ t₀ r ht)) hP
  | ex _ hP ih =>
    intro k t₀ r ht
    subst ht
    have h' := ih t₀.wkG r.wkG rfl
    rw [← CTm9BA.ssubst_wkG] at h'
    exact .conseq (g _ rfl) _ (.exReg (g _ rfl) _ h') hP
  | bot hP =>
    intro k t₀ r _
    exact .conseq (g _ rfl) _ (.subEffectReg (g _ rfl) _ (.bot (g _ rfl) _) (𝓔.one_le _ _)) hP

end Beta

end Ref

end SSA
