module

public import Silmaril.SSA.Krishnaswami.Conc.MetaDerived.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaDerived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR T.parts Γ l}

theorem FmlIn.proof_assn_eq_emp {E : FmlIn T Γ} (hE : ∀ γ, T.sem (E.at γ) = {emp}) :
    E.assn = Assn.emp :=
  Assn.ext fun γ => Set.ext fun q =>
    ⟨fun ⟨h1, h2⟩ => Prod.ext (by rw [hE] at h1; exact h1) h2, fun h => by
      obtain rfl : q = emp := h
      exact ⟨by rw [hE]; rfl, rfl⟩⟩

theorem CDer.proof_forkBoth (μ : Mode) {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : μ = .tot → ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDer Sg 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact .forkTotal hP (hP' rfl) hc hr
  | part =>
    refine .fork hP (.narrowReg .part hc (SubD.arr ?_ (Fx.le_refl φ))) hr
    exact Std.star_mono (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (Std.entails_refl _)

theorem CDer.proof_spawn (hlaw : CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P E : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : μ = .tot → ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hE : ∀ γ, T.sem (E.at γ) = {emp})
    (hc : CDer Sg 𝓔 Ax (.reg μ (.arr .unit (obsA T (.unit :: Γ) E.lv ∅) φ) c
      ((obsA T Γ E.lv ∅).star P.assn) εc))
    (hr : CDer Sg 𝓔 Ax (.reg μ L r F ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.spawn P E c r) (P.assn.star F)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq 𝓔.detachAny ε)))) := by
  have hd : CDer Sg 𝓔 Ax (.reg μ L.wk (.detach (.var .z) r.wk)
      ((handle (.var .z) E.wk).star F.wk) (𝓔.wk (𝓔.seq 𝓔.detachAny ε))) :=
    .subEffectReg μ (.detach μ (fun γ pq h => by rw [FmlIn.wk_at, hE] at h; exact h)
      (hr.wk_reg hlaw _)) (𝓔.detach_wk_le _ ε)
  have hc' : CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsA T (.unit :: Γ) E.lv ∅).star E.wk.assn) φ) c
      ((obsA T Γ E.lv ∅).star P.assn) εc) := by
    rw [FmlIn.proof_assn_eq_emp (E := E.wk) fun γ => hE γ.1, Std.star_emp]
    exact hc
  exact CDer.proof_forkBoth μ hP hP' hc' hd

theorem CDer.proof_par_of_join (hlaw : CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlIn T Γ} {P₂ Q₂ F : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P₁.at γ)) (hP' : μ = .tot → ∀ γ, ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (h₁ : CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      ((obsA T Γ Q₁.lv ∅).star P₁.assn) ε₁))
    (h₂ : CDer Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hj : CDer Sg 𝓔 Ax (.reg μ L.wk (.join (.var .z) r.wk)
      ((handle (.var .z) Q₁.wk).star (Q₂.star F).wk) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) := by
  -- the exit of the second thread
  have hlam := CDer.lam μ (hj.wk_reg hlaw .unit)
  -- the second thread, with `⟨join(a)⟩ · ε` after its exit and `handle(a, Q₁) ∗ F` beside it
  have h₂' := CDer.frameReg μ (.thenReg μ (h₂.wk_reg hlaw (.base T.tid))
    (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε))) ((handle (.var .z) Q₁.wk).star F.wk)
  have hsub : SubD
      (.arr .unit ((handle (.var .z) Q₁.wk).star (Q₂.star F).wk).wk
        (𝓔.fx (𝓔.wk (A := .unit) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk (A := .base T.tid) ε)))))
      ((((LTyR.arr .unit Q₂.wk Fx.one : LTyR T.parts Γ _).wk (A := .base T.tid)).seq
        (𝓔.fx (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))).star
          ((handle (.var .z) Q₁.wk).star F.wk)) := by
    show SubD (.arr .unit ((handle (.var .z) Q₁.wk).wk.star (Q₂.wk.wk.star F.wk.wk)) _)
      (.arr .unit (Q₂.wk.wk.star ((handle (.var .z) Q₁.wk).wk.star F.wk.wk))
        (Fx.one.both (𝓔.fx (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))))
    exact .arr (Std.entails_of_eq (Std.star_left_comm _ _ _))
      ((𝓔.fx_wk _).trans (Fx.both_le_right _ _))
  have hs := CDer.sletReg μ hlam (.narrowReg μ h₂' hsub)
  refine CDer.proof_forkBoth μ hP hP' h₁ (.subEffectReg μ (.conseq μ hs ?_) (𝓔.joinT_wk_le _ ε₂ ε))
  exact Std.entails_of_eq (Std.star_left_comm (handle (.var .z) Q₁.wk) P₂.wk F.wk)

theorem CDer.proof_parObs (hlaw : CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlIn T Γ} {P₂ Q₂ F : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P₁.at γ)) (hP' : μ = .tot → ∀ γ, ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (hb : Below Q₁.lv m O)
    (h₁ : CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      ((obsA T Γ Q₁.lv ∅).star P₁.assn) ε₁))
    (h₂ : CDer Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : CDer Sg 𝓔 Ax (.reg μ L r (((obsA T Γ m O).star Q₁.assn).star (Q₂.star F)) ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star ((obsA T Γ m O).star F)))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) := by
  refine CDer.proof_par_of_join hlaw μ hP hP' h₁ h₂ (.conseq μ
    (Std.CDer.joinObs μ (Q := Q₁.wk) (F := (Q₂.star F).wk) (m := m) (O := O) hb
      (hr.wk_reg hlaw (.base T.tid))) (Std.entails_of_eq ?_))
  simp only [Std.wk_star, Std.obsA_wk]
  ac_rfl

end Ref

end SSA
