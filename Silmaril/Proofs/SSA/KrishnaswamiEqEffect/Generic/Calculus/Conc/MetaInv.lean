module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaInv.Defs

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaInv.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CDerOn.proof_exReg_ren {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {Δ Δ' : Ctx S} {ζ : Comp Δ}
    {Y : S.Ty} {ζ' : Comp Δ'} (ι : MRen ζ ζ') (π : MRen ζ' (ζ.g (A := Y)))
    (hιπ : ι.comp π = MRen.wkG) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Δ l} {r : CTm T Δ ζ l .reg} {Q : CAssn T Δ'} {ε : 𝓔.E Δ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ (L.ren ι.all) (r.ren ι) Q (𝓔.ren ι.all ε))) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L r (Q.ren π.all).ex ε) := by
  have h' : CDerOn 𝒪 𝓔 Ax R (.reg μ ((L.ren ι.all).ren π.all) ((r.ren ι).ren π) (Q.ren π.all)
      (𝓔.ren π.all (𝓔.ren ι.all ε))) := h.ren_typing hq hE hE' trivial π
  have hall : ι.all.comp π.all = Ren.wk := congrArg MRen.all hιπ
  rw [LTyR.ren_ren, CTm.ren_ren, CEffAlg.ren_ren (𝓔 := 𝓔), hιπ, hall, ← LTyR.wk_eq_ren, ← CEffAlg.wk_eq_ren (𝓔 := 𝓔)] at h'
  exact .exReg hx _ h'

theorem CDerOn.proof_exReg_under {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {A Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T (A :: Γ) ξ.c l .reg}
    {Q : CAssn T (A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk.wk (r.ren MRen.wkG.liftC) Q (𝓔.wk (𝓔.wk ε)))) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk r Q.exUnder (𝓔.wk ε)) := by
  have e : Q.exUnder = (Q.ren Ren.swap₁).ex := congrArg Assn.ex (Assn.ext fun δ => by
    show Q.sat ((δ.1.1, δ.2), δ.1.2) = Q.sat (T.parts.renEnv Ren.swap₁ δ)
    rw [Interpretation.renEnv_swap₁])
  rw [e]
  refine CDerOn.proof_exReg_ren hq hx hE hE' MRen.wkG.liftC SSA.Ref.MRen.swap₁ ?_ ?_
  · refine MRen.ext' ?_ ?_ <;>
      · funext B x
        cases x <;> rfl
  · have eL : (L.wk (A := Y)).wk (A := A) = (L.wk (A := A)).ren Ren.wk.lift := by
      rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.wk_eq_ren, LTyR.ren_ren, LTyR.ren_ren]
      rfl
    have eε : 𝓔.wk (A := A) (𝓔.wk (A := Y) ε) = 𝓔.ren Ren.wk.lift (𝓔.wk (A := A) ε) := by
      rw [CEffAlg.wk_eq_ren (𝓔 := 𝓔), CEffAlg.wk_eq_ren (𝓔 := 𝓔), CEffAlg.wk_eq_ren (𝓔 := 𝓔), CEffAlg.ren_ren (𝓔 := 𝓔), CEffAlg.ren_ren (𝓔 := 𝓔)]
      rfl
    rw [MRen.liftC_all, MRen.wkG_all, ← eL, ← eε]
    exact h

theorem CDerOn.proof_exReg_under₂ {R : Bool → CRuleD16 → Prop} (hq : R false .conseq) (hx : R false .exReg)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {A B Y : S.Ty}
    {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    {Q : CAssn T (B :: A :: Y :: Γ)} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R
      (.reg μ L.wk.wk.wk (r.ren MRen.wkG.liftC.liftC) Q (𝓔.wk (𝓔.wk (𝓔.wk ε))))) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk.wk r Q.exUnder₂ (𝓔.wk (𝓔.wk ε))) := by
  have e : Q.exUnder₂ = (Q.ren Ren.swap₂).ex := congrArg Assn.ex (Assn.ext fun δ => by
    show Q.sat (((δ.1.1.1, δ.2), δ.1.1.2), δ.1.2) = Q.sat (T.parts.renEnv Ren.swap₂ δ)
    rw [Interpretation.renEnv_swap₂])
  rw [e]
  refine CDerOn.proof_exReg_ren hq hx hE hE' MRen.wkG.liftC.liftC SSA.Ref.MRen.swap₂ ?_ ?_
  · refine MRen.ext' ?_ ?_ <;>
      · funext C x
        rcases x with _ | (_ | x) <;> rfl
  · have eL : ((L.wk (A := Y)).wk (A := A)).wk (A := B) =
        ((L.wk (A := A)).wk (A := B)).ren Ren.wk.lift.lift := by
      simp only [LTyR.wk_eq_ren, LTyR.ren_ren]
      rfl
    have eε : 𝓔.wk (A := B) (𝓔.wk (A := A) (𝓔.wk (A := Y) ε)) =
        𝓔.ren Ren.wk.lift.lift (𝓔.wk (A := B) (𝓔.wk (A := A) ε)) := by
      simp only [CEffAlg.wk_eq_ren (𝓔 := 𝓔), CEffAlg.ren_ren (𝓔 := 𝓔)]
      rfl
    rw [MRen.liftC_all, MRen.liftC_all, MRen.wkG_all, ← eL, ← eε]
    exact h

section Step

variable {X : CJudg T 𝓔 → Prop} {c : CRuleD16} {bc : Bool} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem CStep.proof_fix_inv (hc : c.isStr = false) {k k' : S.LTy} {s : CTm T Γ ξ l (.lab k)}
    {t : CTm T Γ ξ (.prod k k') (.lab k')} {M : LTyR T.parts Γ k'}
    (h : CStep 𝒪 𝓔 Ax X c bc (.lab μ L (.fix s t) M)) :
    (μ = .part ∧ ∃ K : LTyR T.parts Γ k, X (.lab .part L s K) ∧ X (.lab .part (.prod K M) t M)) ∨
    (μ = .tot ∧ ∃ (O : S.Ty) (K : LTyR T.parts Γ k) (M₀ : LTyR T.parts (O :: Γ) k')
        (ρ : T.parts.ty O → T.parts.ty O → Prop)
        (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)),
      WellFounded ρ ∧ M = M₀.ex ∧ X (.lab .tot L s K) ∧
        X (.lab .tot (.prod K.wk (M₀.lower ρ hρ)) t.wkG M₀)) := by
  cases h with
  | fix h h' => exact .inl ⟨rfl, _, h, h'⟩
  | fixTotal ρ hρ hwf h h' => exact .inr ⟨rfl, _, _, _, ρ, hρ, hwf, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_app_inv (hc : c.isStr = false) {A : S.Ty} {t : CTm T Γ ξ l (.lab (.arr A))}
    {v : Tm S .pure ξ.ctx A} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.app t v) P ε)) :
    ∃ (P' : CAssn T (A :: Γ)) (φ : Fx),
      P = P'.subst v.lg ∧ φ.le (𝓔.fx ε) ∧ X (.lab μ L t (.arr A P' φ)) := by
  cases h with
  | app μ h v hφ => exact ⟨_, _, rfl, hφ, h⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_let_inv (hc : c.isStr = false) {A : S.Ty} {v : Tm S .pure ξ.ctx A}
    {r : CTm T (A :: Γ) ξ.c l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.let_ v r) P ε)) :
    X (.reg μ L.wk r (P.wk.and (Assn.eqTop v.lg)) (𝓔.wk ε)) := by
  cases h with
  | let_ μ h => exact h
  | _ => exact absurd hc (by decide)

theorem CStep.proof_letpair_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.letpair v r) P ε)) :
    X (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v.lg)) (𝓔.wk (𝓔.wk ε))) := by
  cases h with
  | letpair μ h => exact h
  | _ => exact absurd hc (by decide)

theorem CStep.proof_case_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.case v r₁ r₂) P ε)) :
    ∃ ε₁ ε₂ : 𝓔.E Γ, ε = 𝓔.join ε₁ ε₂ ∧
      X (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v.lg)) (𝓔.wk ε₁)) ∧
      X (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v.lg)) (𝓔.wk ε₂)) := by
  cases h with
  | case μ h h' => exact ⟨_, _, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_sletReg_inv (hc : c.isStr = false) {k : S.LTy} {t : CTm T Γ ξ l (.lab k)}
    {r : CTm T Γ ξ k .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.slet t r) P ε)) :
    ∃ M : LTyR T.parts Γ k, X (.lab μ L t M) ∧ X (.reg μ M r P ε) := by
  cases h with
  | sletReg μ h h' => exact ⟨_, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_op_inv (hc : c.isStr = false) {f : S.EOp} {v : Tm S .pure ξ.ctx (S.esrc f)}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.op f v r) P ε)) :
    ∃ (a : (𝒪.sp f).AnnIn Γ) (e : Tm S .pure Γ (𝒪.sp f).G) (F : CAssn T Γ)
      (F' : CAssn T (S.etrg f :: Γ)) (ε₀ : 𝓔.E Γ),
      P = (OpSpec.preAt a v.lg e).star F ∧ ε = 𝓔.seq (𝓔.act f v.lg) ε₀ ∧
      (∀ γ, (𝒪.sp f).side (a.at γ)) ∧ OpSpec.Exch a v.lg e F F' ∧
      (X (.reg μ L.wk r ((OpSpec.postAt a v.lg e).star F') (𝓔.wk ε₀)) ∨
        (𝒪.fresh f ∧ X (.reg μ L.wk r
          (((OpSpec.postAt a v.lg e).star F').and Assn.fresh) (𝓔.wk ε₀)))) := by
  cases h with
  | op μ a v e hside hex h => exact ⟨a, e, _, _, _, rfl, rfl, hside, hex, .inl h⟩
  | opFresh μ a v e hf hside hex h => exact ⟨a, e, _, _, _, rfl, rfl, hside, hex, .inr ⟨hf, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_fork_inv (hc : c.isStr = false) {P Q : FmlIn T Γ} {c' : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {P' : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.fork P Q c' r) P' ε)) :
    ∃ (F Φ : CAssn T Γ) (φ : Fx) (εc ε₀ : 𝓔.E Γ),
      P' = P.assn.star F ∧ ε = 𝓔.seq 𝓔.fork (𝓔.par εc ε₀) ∧ Φ.IsPure ∧ P'.Entails Φ ∧
      (∀ γ, (P'.sat γ).Nonempty → Precise T.sem (P.at γ)) ∧
      X (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε₀)) ∧
      ((μ = .part ∧ X (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c'
          (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc)) ∨
        (μ = .tot ∧ (∀ γ, (P'.sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p) ∧
          X (.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c'
            (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))) := by
  cases h with
  | fork hΦ hent hP h h' => exact ⟨_, _, _, _, _, rfl, rfl, hΦ, hent, hP, h', .inl ⟨rfl, h⟩⟩
  | forkTotal hΦ hent hP hH h h' =>
    exact ⟨_, _, _, _, _, rfl, rfl, hΦ, hent, hP, h', .inr ⟨rfl, hH, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_join_inv (hc : c.isStr = false) {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.join v r) P ε)) :
    ∃ (Q : FmlIn T Γ) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ), ε = 𝓔.seq (𝓔.joinT v.lg) ε₀ ∧
      ((μ = .part ∧ P = (handle v.lg Q).star F ∧ X (.reg .part L r (Q.assn.star F) ε₀)) ∨
        (μ = .tot ∧ ∃ (m : WithTop ℕ) (O : Finset ℕ), Below Q.lv m O ∧
          P = ((Designated.Ref.obsA T Γ m O).star (handle v.lg Q)).star F ∧
          X (.reg .tot L r (((Designated.Ref.obsA T Γ m O).star Q.assn).star F) ε₀))) := by
  cases h with
  | join h => exact ⟨_, _, _, rfl, .inl ⟨rfl, rfl, h⟩⟩
  | joinTotal hb h => exact ⟨_, _, _, rfl, .inr ⟨rfl, _, _, hb, rfl, h⟩⟩
  | _ => exact absurd hc (by decide)

theorem CStep.proof_acquire_inv (hc : c.isStr = false) {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c bc (.reg μ L (.acquire v r) P ε)) :
    ∃ (Rl : FmlIn T Γ) (F : CAssn T Γ) (m : WithTop ℕ) (O : Finset ℕ) (ε₀ : 𝓔.E Γ)
        (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1),
      (μ = .tot → Below Rl.lv m O) ∧
      P = ((Designated.Ref.obsA T Γ m O).star (lockA x hx hx' v.lg Rl)).star F ∧
      X (.reg μ L r ((((Designated.Ref.obsA T Γ m (insert Rl.lv O)).star Rl.assn).star
        (heldA x hx hx' v.lg Rl)).star F) ε₀) ∧
      (ε = 𝓔.seq (𝓔.acquire v.lg) ε₀ ∨ (x = 1 ∧ ε = 𝓔.seq (𝓔.acquire1 v.lg) ε₀)) := by
  cases h with
  | acquire μ hb h => exact ⟨_, _, _, _, _, _, _, _, hb, rfl, h, .inl rfl⟩
  | acquire1 μ hb h => exact ⟨_, _, _, _, _, 1, one_pos, le_refl 1, hb, rfl, h, .inr ⟨rfl, rfl⟩⟩
  | _ => exact absurd hc (by decide)

end Step

section Invert

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.proof_let_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (v : Tm S .pure ξ.ctx A) (r : CTm T (A :: Γ) ξ.c l .reg), t = .let_ v r →
      CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk r (P.wk.and (Assn.eqTop v.lg)) (𝓔.wk ε)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A v r ht
    subst ht
    exact (CStep.proof_let_inv hc hs).block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
      (𝓔.le_conseq (Vff77e904.Ref.CEffAlg.le_wk hle) fun _ _ hw => hw.1)
  | or _ _ hP ih₁ ih₂ =>
    intro A v r ht
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ v r ht) (ih₂ v r ht))
      fun γ _ hw => (hP γ.1 hw.1).imp (fun h => ⟨h, hw.2⟩) fun h => ⟨h, hw.2⟩
  | ex _ hP ih =>
    intro A v r ht
    subst ht
    exact .conseq (hS _ rfl) _
      (CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE'
        (ih v (r.ren MRen.wkG.liftC) (CTm.wkG_let_ v r)))
      fun γ w hw => by
        obtain ⟨y, hy⟩ := hP γ.1 hw.1
        exact ⟨y, hy, (hw.2 : γ.2 = _).trans (T.parts.val_lg_wkG v γ.1 y).symm⟩
  | bot hP =>
    intro A v r _
    exact .of_bot hS fun γ _ hw => hP γ.1 hw.1

theorem GenReg.proof_letpair_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure ξ.ctx (.prod A B)) (r : CTm T (B :: A :: Γ) ξ.c.c l .reg),
      t = .letpair v r →
      CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v.lg)) (𝓔.wk (𝓔.wk ε))) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A B v r ht
    subst ht
    exact (CStep.proof_letpair_inv hc hs).block_reg hS hμ hL.wk.wk
      (fun γ _ hw => ⟨hP γ.1.1 hw.1, hw.2⟩)
      (𝓔.le_conseq (Vff77e904.Ref.CEffAlg.le_wk (Vff77e904.Ref.CEffAlg.le_wk hle)) fun _ _ hw => hw.1)
  | or _ _ hP ih₁ ih₂ =>
    intro A B v r ht
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ (ih₁ v r ht) (ih₂ v r ht))
      fun γ _ hw => (hP γ.1.1 hw.1).imp (fun h => ⟨h, hw.2⟩) fun h => ⟨h, hw.2⟩
  | ex _ hP ih =>
    intro A B v r ht
    subst ht
    exact .conseq (hS _ rfl) _
      (CDerOn.proof_exReg_under₂ (hS _ rfl) (hS _ rfl) hE hE'
        (ih v (r.ren MRen.wkG.liftC.liftC) (CTm.wkG_letpair v r)))
      fun γ w hw => by
        obtain ⟨y, hy⟩ := hP γ.1.1 hw.1
        exact ⟨y, hy, (T.parts.val_lg_wkG v γ.1.1 y).trans hw.2⟩
  | bot hP =>
    intro A B v r _
    exact .of_bot hS fun γ _ hw => hP γ.1.1 hw.1

theorem GenReg.proof_case_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A B : S.Ty} (v : Tm S .pure ξ.ctx (.sum A B)) (r₁ : CTm T (A :: Γ) ξ.c l .reg)
      (r₂ : CTm T (B :: Γ) ξ.c l .reg), t = .case v r₁ r₂ →
      CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v.lg)) (𝓔.wk ε)) ∧
      CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v.lg)) (𝓔.wk ε)) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A B v r₁ r₂ ht
    subst ht
    obtain ⟨ε₁, ε₂, rfl, h₁, h₂⟩ := CStep.proof_case_inv hc hs
    exact ⟨h₁.block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
        (𝓔.le_conseq (Vff77e904.Ref.CEffAlg.le_wk (𝓔.le_trans (𝓔.le_join_left _ _ _) hle)) fun _ _ hw => hw.1),
      h₂.block_reg hS hμ hL.wk (fun γ _ hw => ⟨hP γ.1 hw.1, hw.2⟩)
        (𝓔.le_conseq (Vff77e904.Ref.CEffAlg.le_wk (𝓔.le_trans (𝓔.le_join_right _ _ _) hle))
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
    have h' := ih v (r₁.ren MRen.wkG.liftC) (r₂.ren MRen.wkG.liftC) (CTm.wkG_case v r₁ r₂)
    exact ⟨.conseq (hS _ rfl) _ (CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE' h'.1)
        fun γ w hw => by
          obtain ⟨y, hy⟩ := hP γ.1 hw.1
          exact ⟨y, hy, (T.parts.val_lg_wkG v γ.1 y).trans hw.2⟩,
      .conseq (hS _ rfl) _ (CDerOn.proof_exReg_under (hS _ rfl) (hS _ rfl) hE hE' h'.2)
        fun γ w hw => by
          obtain ⟨y, hy⟩ := hP γ.1 hw.1
          exact ⟨y, hy, (T.parts.val_lg_wkG v γ.1 y).trans hw.2⟩⟩
  | bot hP =>
    intro A B v r₁ r₂ _
    exact ⟨.of_bot hS fun γ _ hw => hP γ.1 hw.1, .of_bot hS fun γ _ hw => hP γ.1 hw.1⟩

theorem GenReg.proof_app_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (t₀ : CTm T Γ ξ l (.lab (.arr A))) (v : Tm S .pure ξ.ctx A), t = .app t₀ v →
      P.Entails .bot ∨ ∃ (P' : CAssn T (A :: Γ)) (φ : Fx),
        P.Entails (P'.subst v.lg) ∧ φ.le (𝓔.fx ε) ∧ CDerOn 𝒪 𝓔 Ax R (.lab μ L t₀ (.arr A P' φ)) :=
            by
  induction h with
  | @rule Γ ξ l μ μ₀ L L₀ r P P₀ ε ε₀ c hR hc hs hμ hL hP hle =>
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
    rcases ih t₀.wkG v (CTm.wkG_app t₀ v) with b | ⟨P', φ, e, hφ, h₀⟩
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

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.proof_let_inv {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm T (A :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.let_ v r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk r (P.wk.and (Assn.eqTop v.lg)) (𝓔.wk ε)) :=
  GenReg.proof_let_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r rfl

theorem CDerOn.proof_letpair_inv {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.letpair v r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v.lg)) (𝓔.wk (𝓔.wk ε))) :=
  GenReg.proof_letpair_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r rfl

theorem CDerOn.proof_case_inv {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg}
    {r₂ : CTm T (B :: Γ) ξ.c l .reg} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.case v r₁ r₂) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v.lg)) (𝓔.wk ε)) ∧
    CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v.lg)) (𝓔.wk ε)) :=
  GenReg.proof_case_inv_aux hS hE hE' (h.gen_reg hS hI hE hE') v r₁ r₂ rfl

theorem CDerOn.proof_app_inv {A : S.Ty} {t₀ : CTm T Γ ξ l (.lab (.arr A))} {v : Tm S .pure ξ.ctx A}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.app t₀ v) P ε)) :
    P.Entails .bot ∨ ∃ (P' : CAssn T (A :: Γ)) (φ : Fx),
      P.Entails (P'.subst v.lg) ∧ φ.le (𝓔.fx ε) ∧ CDerOn 𝒪 𝓔 Ax R (.lab μ L t₀ (.arr A P' φ)) :=
  GenReg.proof_app_inv_aux hS (h.gen_reg hS hI hE hE') t₀ v rfl

end Invert

section Beta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.proof_slet_beta_aux {R' : Bool → CRuleD16 → Prop} (H : StoupRules 𝒪 𝓔 Ax R')
    (hsub : ∀ b c, R b c → R' b c) (hI : ¬ R false .roInv)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {k : S.LTy} (t₀ : CTm T Γ ξ l (.lab k)) (r : CTm T Γ ξ k .reg), t = .slet t₀ r →
      CDerOn 𝒪 𝓔 Ax R' (.reg μ L (r.ssubst t₀) P ε) := by
  have g := H.gen
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro k t₀ r ht
    subst ht
    obtain ⟨M, h₁, h₂⟩ := CStep.proof_sletReg_inv hc hs
    have h' := CDerOn.ssubstOn_reg_of_noRoInv H hsub hI h₂ (Mode.Below.refl _) (h₁.mono hsub)
    exact .subEffectReg (g _ rfl) _ (.conseq (g _ rfl) _
      (.narrowReg (g _ rfl) _ (h'.toMode_reg (g _ rfl) hμ) hL) hP) hle
  | or _ _ hP ih₁ ih₂ =>
    intro k t₀ r ht
    exact .conseq (g _ rfl) _ (.or (g _ rfl) _ (ih₁ t₀ r ht) (ih₂ t₀ r ht)) hP
  | ex _ hP ih =>
    intro k t₀ r ht
    subst ht
    have h' := ih t₀.wkG r.wkG rfl
    rw [← CTm.ssubst_wkG] at h'
    exact .conseq (g _ rfl) _ (.exReg (g _ rfl) _ h') hP
  | bot hP =>
    intro k t₀ r _
    exact .conseq (g _ rfl) _ (.subEffectReg (g _ rfl) _ (.bot (g _ rfl) _) (𝓔.one_le _ _)) hP

end Beta

end Ref

end SSA.Va743ddf4
