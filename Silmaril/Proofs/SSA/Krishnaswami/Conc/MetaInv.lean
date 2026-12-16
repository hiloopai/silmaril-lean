module

public import Silmaril.SSA.Krishnaswami.Conc.MetaInv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaInv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

theorem LTyR.proof_ren_ren {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) : {l : S.LTy} →
    (L : LTyR I Γ l) → (L.ren ρ).ren ρ' = L.ren (ρ.comp ρ')
  | _, .arr A P φ => congrArg (fun P => LTyR.arr A P φ) (Assn.ext fun θ => by
      show P.sat (I.renEnv ρ (I.renEnv ρ' θ.1), θ.2) = P.sat (I.renEnv (ρ.comp ρ') θ.1, θ.2)
      rw [I.renEnv_comp])
  | _, .prod L M =>
      show LTyR.prod ((L.ren ρ).ren ρ') ((M.ren ρ).ren ρ') =
          LTyR.prod (L.ren (ρ.comp ρ')) (M.ren (ρ.comp ρ')) from
        congr (congrArg LTyR.prod (proof_ren_ren ρ ρ' L)) (proof_ren_ren ρ ρ' M)
  | _, .top => rfl

theorem Subst.proof_ofRen_comp {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (Subst.ofRen ρ).comp (Subst.ofRen ρ') = Subst.ofRen (ρ.comp ρ') := by
  funext A x
  simp only [Subst.comp, Subst.ofRen, Tm.subst, Tm.up_pure]
  rfl

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CTm.proof_ren_ren {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTm T Γ l P) (ρ : Ren Γ Δ)
    (ρ' : Ren Δ Θ) : (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ') := by
  rw [← CTm.subst_ofRen, ← CTm.subst_ofRen, ← CTm.subst_ofRen, CTm.subst_subst, Subst.proof_ofRen_comp]

theorem CEffAlg.proof_ren_ren {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (ε : 𝓔.E Γ) :
    𝓔.ren ρ' (𝓔.ren ρ ε) = 𝓔.ren (ρ.comp ρ') ε := by
  simp only [CEffAlg.ren]
  rw [𝓔.subst_subst, Subst.proof_ofRen_comp]

theorem CEffAlg.proof_wk_eq_ren {A : S.Ty} (ε : 𝓔.E Γ) : 𝓔.wk (A := A) ε = 𝓔.ren Ren.wk ε := 𝓔.wk_eq ε

theorem CDerOn.proof_exReg_ren {R : CRule → Prop} (hq : R .conseq) (hx : R .exReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {Δ Δ' : Ctx S}
    {Y : S.Ty} (ι : Ren Δ Δ') (π : Ren Δ' (Y :: Δ)) (hιπ : ι.comp π = Ren.wk) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Δ l} {r : CTm T Δ l .reg} {Q : CAssn T Δ'} {ε : 𝓔.E Δ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ (L.ren ι) (r.ren ι) Q (𝓔.ren ι ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L r (Q.ren π).ex ε) := by
  have h' : CDerOn Sg 𝓔 Ax R (.reg μ ((L.ren ι).ren π) ((r.ren ι).ren π) (Q.ren π)
      (𝓔.ren π (𝓔.ren ι ε))) := h.ren_typing hq hE hE' trivial π
  rw [LTyR.proof_ren_ren, CTm.proof_ren_ren, 𝓔.proof_ren_ren, hιπ, ← LTyR.wk_eq_ren, ← 𝓔.proof_wk_eq_ren] at h'
  exact .exReg hx _ h'

theorem Model.proof_renEnv_swap₁ {A Y : S.Ty} (δ : I.env (Y :: A :: Γ)) :
    I.renEnv Ren.swap₁ δ = ((δ.1.1, δ.2), δ.1.2) :=
  I.env_ext fun B x => by
    rw [I.var_renEnv]
    rcases x with _ | (_ | x) <;> rfl

theorem Model.proof_renEnv_swap₂ {A B Y : S.Ty} (δ : I.env (Y :: B :: A :: Γ)) :
    I.renEnv Ren.swap₂ δ = (((δ.1.1.1, δ.2), δ.1.1.2), δ.1.2) :=
  I.env_ext fun C x => by
    rw [I.var_renEnv]
    rcases x with _ | (_ | (_ | x)) <;> rfl

theorem CDerOn.proof_exReg_under {R : CRule → Prop} (hq : R .conseq) (hx : R .exReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {A Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T (A :: Γ) l .reg}
    {Q : CAssn T (A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.ren Ren.wk.lift) Q (𝓔.wk (𝓔.wk ε)))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk r Q.exUnder (𝓔.wk ε)) := by
  have e : Q.exUnder = (Q.ren Ren.swap₁).ex := congrArg Assn.ex (Assn.ext fun δ => by
    show Q.sat ((δ.1.1, δ.2), δ.1.2) = Q.sat (T.parts.renEnv Ren.swap₁ δ)
    rw [Model.proof_renEnv_swap₁])
  rw [e]
  refine CDerOn.proof_exReg_ren hq hx hE hE' Ren.wk.lift Ren.swap₁ ?_ ?_
  · funext B x
    cases x <;> rfl
  · have eL : (L.wk (A := Y)).wk (A := A) = (L.wk (A := A)).ren Ren.wk.lift := by
      rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.proof_ren_ren, LTyR.proof_ren_ren]
      rfl
    have eε : 𝓔.wk (A := A) (𝓔.wk (A := Y) ε) = 𝓔.ren Ren.wk.lift (𝓔.wk (A := A) ε) := by
      rw [𝓔.proof_wk_eq_ren, 𝓔.proof_wk_eq_ren, 𝓔.proof_wk_eq_ren, 𝓔.proof_ren_ren, 𝓔.proof_ren_ren]
      rfl
    rw [← eL, ← eε]
    exact h

theorem CDerOn.proof_exReg_under₂ {R : CRule → Prop} (hq : R .conseq) (hx : R .exReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {A B Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T (B :: A :: Γ) l .reg}
    {Q : CAssn T (B :: A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk.wk (r.ren Ren.wk.lift.lift) Q (𝓔.wk (𝓔.wk (𝓔.wk ε))))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r Q.exUnder₂ (𝓔.wk (𝓔.wk ε))) := by
  have e : Q.exUnder₂ = (Q.ren Ren.swap₂).ex := congrArg Assn.ex (Assn.ext fun δ => by
    show Q.sat (((δ.1.1.1, δ.2), δ.1.1.2), δ.1.2) = Q.sat (T.parts.renEnv Ren.swap₂ δ)
    rw [Model.proof_renEnv_swap₂])
  rw [e]
  refine CDerOn.proof_exReg_ren hq hx hE hE' Ren.wk.lift.lift Ren.swap₂ ?_ ?_
  · funext C x
    rcases x with _ | (_ | x) <;> rfl
  · have eL : ((L.wk (A := Y)).wk (A := A)).wk (A := B) =
        ((L.wk (A := A)).wk (A := B)).ren Ren.wk.lift.lift := by
      simp only [LTyR.wk_eq_ren, LTyR.proof_ren_ren]
      rfl
    have eε : 𝓔.wk (A := B) (𝓔.wk (A := A) (𝓔.wk (A := Y) ε)) =
        𝓔.ren Ren.wk.lift.lift (𝓔.wk (A := B) (𝓔.wk (A := A) ε)) := by
      simp only [𝓔.proof_wk_eq_ren, 𝓔.proof_ren_ren]
      rfl
    rw [← eL, ← eε]
    exact h

theorem Model.proof_val_wk' {A B : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) (b : I.ty B) :
    I.val (v.ren Ren.wk) ((γ, b) : I.env (B :: Γ)) = I.val v γ := by
  rw [I.val_ren, I.renEnv_wk]

section Step

variable {X : CJudg T 𝓔 → Prop} {c : CRule} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem CStep.proof_fix_inv (hc : c.isStr = false) {k k' : S.LTy} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} {M : LTyR T.parts Γ k'}
    (h : CStep Sg 𝓔 Ax X c (.lab μ L (.fix s t) M)) :
    (μ = .part ∧ ∃ K : LTyR T.parts Γ k, X (.lab .part L s K) ∧ X (.lab .part (.prod K M) t M)) ∨
    (μ = .tot ∧ ∃ (O : S.Ty) (K : LTyR T.parts Γ k) (M₀ : LTyR T.parts (O :: Γ) k')
        (ρ : T.parts.ty O → T.parts.ty O → Prop)
        (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)),
      WellFounded ρ ∧ M = M₀.ex ∧ X (.lab .tot L s K) ∧
        X (.lab .tot (.prod K.wk (M₀.lower ρ hρ)) t.wk M₀)) := by
  cases h with
  | fix h h' => exact .inl ⟨rfl, _, h, h'⟩
  | fixTotal ρ hρ hwf h h' => exact .inr ⟨rfl, _, _, _, ρ, hρ, hwf, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_app_inv (hc : c.isStr = false) {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))}
    {v : Tm S .pure Γ A} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.app t v) P ε)) :
    ∃ (P' : CAssn T (A :: Γ)) (φ : Fx),
      P = P'.subst v ∧ φ.le (𝓔.fx ε) ∧ X (.lab μ L t (.arr A P' φ)) := by
  cases h with
  | app μ h v hφ => exact ⟨_, _, rfl, hφ, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_let_inv (hc : c.isStr = false) {A : S.Ty} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.let_ v r) P ε)) :
    X (.reg μ L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) := by
  cases h with
  | let_ μ h => exact h
  | _ => exact absurd hc (by decide)

theorem CStep.proof_letpair_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.letpair v r) P ε)) :
    X (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) := by
  cases h with
  | letpair μ h => exact h
  | _ => exact absurd hc (by decide)

theorem CStep.proof_case_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.case v r₁ r₂) P ε)) :
    ∃ ε₁ ε₂ : 𝓔.E Γ, ε = 𝓔.join ε₁ ε₂ ∧
      X (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε₁)) ∧
      X (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε₂)) := by
  cases h with
  | case μ h h' => exact ⟨_, _, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_sletReg_inv (hc : c.isStr = false) {k : S.LTy} {t : CTm T Γ l (.lab k)}
    {r : CTm T Γ k .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.slet t r) P ε)) :
    ∃ M : LTyR T.parts Γ k, X (.lab μ L t M) ∧ X (.reg μ M r P ε) := by
  cases h with
  | sletReg μ h h' => exact ⟨_, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_op_inv (hc : c.isStr = false) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : CTm T (S.etrg f :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.op f v r) P ε)) :
    ∃ (e : Tm S .pure Γ (Sg.sp f).G) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ),
      P = (liftA T ((Sg.sp f).preAt v e)).star F ∧ ε = 𝓔.seq (𝓔.act f v) ε₀ ∧
      (X (.reg μ L.wk r ((liftA T ((Sg.sp f).postAt v e)).star F.wk) (𝓔.wk ε₀)) ∨
        (Sg.fresh f ∧ X (.reg μ L.wk r
          (((liftA T ((Sg.sp f).postAt v e)).star F.wk).and Assn.fresh) (𝓔.wk ε₀)))) := by
  cases h with
  | op μ v e h => exact ⟨e, _, _, rfl, rfl, .inl h⟩
  | opFresh μ v e hf h => exact ⟨e, _, _, rfl, rfl, .inr ⟨hf, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_inhale_inv (hc : c.isStr = false) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.inhale A Q r) P ε)) :
    ∃ ε₀ : 𝓔.E Γ, ε = 𝓔.seq 𝓔.inhale ε₀ ∧ (μ = .tot → Q.Avail) ∧
      X (.reg μ L.wk r ((liftA T Q).star P.wk) (𝓔.wk ε₀)) := by
  cases h with
  | inhale h => exact ⟨_, rfl, (fun e => nomatch e), h⟩
  | inhaleTotal hav h => exact ⟨_, rfl, fun _ => hav, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_fork_inv (hc : c.isStr = false) {P Q : FmlIn T Γ} {c' : CTm T Γ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) l .reg} {P' : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.fork P Q c' r) P' ε)) :
    ∃ (F : CAssn T Γ) (φ : Fx) (εc ε₀ : 𝓔.E Γ),
      P' = P.assn.star F ∧ ε = 𝓔.seq 𝓔.fork (𝓔.par εc ε₀) ∧ (∀ γ, Precise T.sem (P.at γ)) ∧
      X (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε₀)) ∧
      ((μ = .part ∧ X (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c'
          ((obsA T Γ Q.lv ∅).star P.assn) εc)) ∨
        (μ = .tot ∧ (∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p) ∧
          X (.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c'
            ((obsA T Γ Q.lv ∅).star P.assn) εc))) := by
  cases h with
  | fork hP h h' => exact ⟨_, _, _, _, rfl, rfl, hP, h', .inl ⟨rfl, h⟩⟩
  | forkTotal hP hH h h' => exact ⟨_, _, _, _, rfl, rfl, hP, h', .inr ⟨rfl, hH, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_join_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.join v r) P ε)) :
    ∃ (Q : FmlIn T Γ) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ), ε = 𝓔.seq (𝓔.joinT v) ε₀ ∧
      ((μ = .part ∧ P = (handle v Q).star F ∧ X (.reg .part L r (Q.assn.star F) ε₀)) ∨
        (μ = .tot ∧ ∃ (m : WithTop ℕ) (O : Finset ℕ), Below Q.lv m O ∧
          P = ((obsA T Γ m O).star (handle v Q)).star F ∧
          X (.reg .tot L r (((obsA T Γ m O).star Q.assn).star F) ε₀))) := by
  cases h with
  | join h => exact ⟨_, _, _, rfl, .inl ⟨rfl, rfl, h⟩⟩
  | joinTotal hb h => exact ⟨_, _, _, rfl, .inr ⟨rfl, _, _, hb, rfl, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_acquire_inv (hc : c.isStr = false) {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep Sg 𝓔 Ax X c (.reg μ L (.acquire v r) P ε)) :
    ∃ (Rl : FmlIn T Γ) (F : CAssn T Γ) (m : WithTop ℕ) (O : Finset ℕ) (ε₀ : 𝓔.E Γ)
        (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1),
      (μ = .tot → Below Rl.lv m O) ∧
      P = ((obsA T Γ m O).star (lockA x hx hx' v Rl)).star F ∧
      X (.reg μ L r ((((obsA T Γ m (insert Rl.lv O)).star Rl.assn).star
        (heldA x hx hx' v Rl)).star F) ε₀) ∧
      (ε = 𝓔.seq (𝓔.acquire v) ε₀ ∨ (x = 1 ∧ ε = 𝓔.seq (𝓔.acquire1 v) ε₀)) := by
  cases h with
  | acquire μ hb h => exact ⟨_, _, _, _, _, _, _, _, hb, rfl, h, .inl rfl⟩
  | acquire1 μ hb h => exact ⟨_, _, _, _, _, 1, one_pos, le_refl 1, hb, rfl, h, .inr ⟨rfl, rfl⟩⟩
  | _ => exact absurd hc (by decide)

end Step

section Invert

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.proof_let_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (v : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg), t = .let_ v r →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A v r ht
    subst ht
    exact (CStep.proof_let_inv hc hs).block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
      (𝓔.le_conseq (CEffAlg.le_wk hle) fun _ _ hw => hw.1)
  | or _ _ hP ih₁ ih₂ =>
    intro A v r ht
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ v r ht) (ih₂ v r ht))
      fun γ _ hw => (hP γ.1 hw.1).imp (fun h => ⟨h, hw.2⟩) fun h => ⟨h, hw.2⟩
  | ex _ hP ih =>
    intro A v r ht
    subst ht
    exact .conseq (hS _ rfl) _
      (CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE' (ih (v.ren Ren.wk) (r.ren Ren.wk.lift) rfl))
      fun γ w hw => by
        obtain ⟨y, hy⟩ := hP γ.1 hw.1
        exact ⟨y, hy, (hw.2 : γ.2 = _).trans (Model.proof_val_wk' v γ.1 y).symm⟩
  | bot hP =>
    intro A v r _
    exact .of_bot hS fun γ _ hw => hP γ.1 hw.1

theorem GenReg.proof_letpair_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) (r : CTm T (B :: A :: Γ) l .reg),
      t = .letpair v r →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A B v r ht
    subst ht
    exact (CStep.proof_letpair_inv hc hs).block_reg hS hμ hL.wk.wk
      (fun γ _ hw => ⟨hP γ.1.1 hw.1, hw.2⟩)
      (𝓔.le_conseq (CEffAlg.le_wk (CEffAlg.le_wk hle)) fun _ _ hw => hw.1)
  | or _ _ hP ih₁ ih₂ =>
    intro A B v r ht
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ v r ht) (ih₂ v r ht))
      fun γ _ hw => (hP γ.1.1 hw.1).imp (fun h => ⟨h, hw.2⟩) fun h => ⟨h, hw.2⟩
  | ex _ hP ih =>
    intro A B v r ht
    subst ht
    exact .conseq (hS _ rfl) _
      (CDerOn.proof_exReg_under₂ (hS _ rfl) (hS _ rfl) hE hE'
        (ih (v.ren Ren.wk) (r.ren Ren.wk.lift.lift) rfl))
      fun γ w hw => by
        obtain ⟨y, hy⟩ := hP γ.1.1 hw.1
        exact ⟨y, hy, (Model.proof_val_wk' v γ.1.1 y).trans hw.2⟩
  | bot hP =>
    intro A B v r _
    exact .of_bot hS fun γ _ hw => hP γ.1.1 hw.1

theorem GenReg.proof_case_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) (r₁ : CTm T (A :: Γ) l .reg)
      (r₂ : CTm T (B :: Γ) l .reg), t = .case v r₁ r₂ →
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε)) ∧
      CDerOn Sg 𝓔 Ax R (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A B v r₁ r₂ ht
    subst ht
    obtain ⟨ε₁, ε₂, rfl, h₁, h₂⟩ := CStep.proof_case_inv hc hs
    exact ⟨h₁.block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
        (𝓔.le_conseq (CEffAlg.le_wk (𝓔.le_trans (𝓔.le_join_left _ _ _) hle)) fun _ _ hw => hw.1),
      h₂.block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
        (𝓔.le_conseq (CEffAlg.le_wk (𝓔.le_trans (𝓔.le_join_right _ _ _) hle))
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
    have h' := ih (v.ren Ren.wk) (r₁.ren Ren.wk.lift) (r₂.ren Ren.wk.lift) rfl
    exact ⟨.conseq (hS _ rfl) _ (CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE' h'.1)
        fun γ w hw => by
          obtain ⟨y, hy⟩ := hP γ.1 hw.1
          exact ⟨y, hy, (Model.proof_val_wk' v γ.1 y).trans hw.2⟩,
      .conseq (hS _ rfl) _ (CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE' h'.2)
        fun γ w hw => by
          obtain ⟨y, hy⟩ := hP γ.1 hw.1
          exact ⟨y, hy, (Model.proof_val_wk' v γ.1 y).trans hw.2⟩⟩
  | bot hP =>
    intro A B v r₁ r₂ _
    exact ⟨.of_bot hS fun γ _ hw => hP γ.1 hw.1, .of_bot hS fun γ _ hw => hP γ.1 hw.1⟩

theorem GenReg.proof_app_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (t₀ : CTm T Γ l (.lab (.arr A))) (v : Tm S .pure Γ A), t = .app t₀ v →
      P.Entails .bot ∨ ∃ (P' : CAssn T (A :: Γ)) (φ : Fx),
        P.Entails (P'.subst v) ∧ φ.le (𝓔.fx ε) ∧ CDerOn Sg 𝓔 Ax R (.lab μ L t₀ (.arr A P' φ)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A t₀ v ht
    subst ht
    obtain ⟨P', φ, rfl, hφ, h₀⟩ := CStep.proof_app_inv hc hs
    exact .inr ⟨P', φ, hP, hφ.trans (𝓔.fx_le hle), h₀.block_lab hS hμ hL (SubD.refl _)⟩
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
    rcases ih t₀.wk (v.ren Ren.wk) rfl with b | ⟨P', φ, e, hφ, h₀⟩
    · exact .inl fun γ _ hw => by
        obtain ⟨y, hy⟩ := hP γ hw
        exact b (γ, y) hy
    · rw [𝓔.fx_wk_eq] at hφ
      refine .inr ⟨P'.exUnder, φ, fun γ w hw => ?_, hφ, .exLab (hS _ rfl) _ h₀⟩
      obtain ⟨y, hy⟩ := hP γ hw
      have h' := e (γ, y) hy
      refine ⟨y, ?_⟩
      show w ∈ P'.sat ((γ, y), T.parts.val v γ)
      rw [← Model.proof_val_wk' v γ y]
      exact h'
  | bot hP =>
    intro A t₀ v _
    exact .inl hP

end Invert

section Beta

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.proof_slet_beta_aux (hlaw : CLaw.SubstClosed 𝓔 Ax) (hI : ¬ R .roInv)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {k : S.LTy} (t₀ : CTm T Γ l (.lab k)) (r : CTm T Γ k .reg), t = .slet t₀ r →
      CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t₀) P ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro k t₀ r ht
    subst ht
    obtain ⟨M, h₁, h₂⟩ := CStep.proof_sletReg_inv hc hs
    have h' := CDerOn.ssubst_reg_of_noRoInv hlaw (fun c hc e => hI (e ▸ hc)) h₂ (Mode.Below.refl _)
      h₁.toCDer
    exact .subEffectReg _ (.conseq _ (.narrowReg _ (h'.toMode_reg hμ) hL) hP) hle
  | or _ _ hP ih₁ ih₂ =>
    intro k t₀ r ht
    exact .conseq _ (.or _ (ih₁ t₀ r ht) (ih₂ t₀ r ht)) hP
  | ex _ hP ih =>
    intro k t₀ r ht
    subst ht
    have h' := ih t₀.wk r.wk rfl
    rw [← CTm.ssubst_wk] at h'
    exact .conseq _ (.exReg _ h') hP
  | bot hP =>
    intro k t₀ r _
    exact .conseq _ (.subEffectReg _ (.bot _) (𝓔.one_le _ _)) hP

end Beta

end Ref

end SSA
