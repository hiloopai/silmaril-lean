module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaDerived.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l}

theorem Proofs.CDer.forkBoth (μ : Mode) {P Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer 𝒪 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact .forkTotal hΦ hent hP (hP' rfl) hc hr
  | part =>
    refine .fork hΦ hent hP (.narrowReg .part hc (SubD.arr ?_ (Fx.le_refl φ))) hr
    exact star_mono (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (entails_refl _)

theorem Proofs.CDer.spawn (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P E : FmlIn T Γ} {F Φ : CAssn T Γ}
    {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T Γ ξ l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hE : ∀ γ, T.sem (E.at γ) = {emp})
    (hc : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit (Designated.Ref.obsA T (.unit :: Γ) E.lv ∅) φ) c
      (((Designated.Ref.obsA T Γ E.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer 𝒪 𝓔 Ax (.reg μ L r F ε)) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.spawn P E c r) (P.assn.star F)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq 𝓔.detachAny ε)))) := by
  have hd : CDer 𝒪 𝓔 Ax (.reg μ L.wk (.detach (.var .z) r.wk)
      ((handle (.var .z) E.wk).star F.wk) (𝓔.wk (𝓔.seq 𝓔.detachAny ε))) :=
    .subEffectReg μ (.detach μ (fun γ pq h => by rw [FmlIn.wk_at, hE] at h; exact h)
      (hr.wk_reg hlaw _)) (𝓔.detach_wk_le _ ε)
  have hc' : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) E.lv ∅).star E.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ E.lv ∅).star P.assn).and Φ) εc) := by
    rw [FmlIn.assn_eq_emp (E := E.wk) fun γ => hE γ.1, star_emp]
    exact hc
  exact Proofs.CDer.forkBoth μ hΦ hent hP hP' hc' hd

theorem Proofs.CDer.par_of_join (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlIn T Γ}
    {P₂ Q₂ F Φ : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T Γ ξ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star F)).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty → Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (h₁ : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((Designated.Ref.obsA T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hj : CDer 𝒪 𝓔 Ax (.reg μ L.wk (.join (.var .z) r.wk)
      ((handle (.var .z) Q₁.wk).star (Q₂.star F).wk) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) := by
  -- the exit of the second thread
  have hlam := V60339516.Ref.CDer.lam μ (hj.wk_reg hlaw .unit)
  -- the second thread, with `⟨join(a)⟩ · ε` after its exit and `handle(a, Q₁) ∗ F` beside it
  have h₂' := V60339516.Ref.CDer.frameReg μ (.thenReg μ (h₂.wk_reg hlaw (.base T.tid))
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
    exact .arr (entails_of_eq (star_left_comm _ _ _))
      ((𝓔.fx_wk _).trans (Fx.both_le_right _ _))
  have hs := V60339516.Ref.CDer.sletReg μ hlam (.narrowReg μ h₂' hsub)
  refine Proofs.CDer.forkBoth μ hΦ hent hP hP' h₁ (.subEffectReg μ (.conseq μ hs ?_) (𝓔.joinT_wk_le _ ε₂ ε))
  exact entails_of_eq (star_left_comm (handle (.var .z) Q₁.wk) P₂.wk F.wk)

theorem Proofs.CDer.parObs (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlIn T Γ}
    {P₂ Q₂ F Φ : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star ((Designated.Ref.obsA T Γ m O).star F))).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star ((Designated.Ref.obsA T Γ m O).star F))).sat γ).Nonempty →
      Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star ((Designated.Ref.obsA T Γ m O).star F))).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (hb : Below Q₁.lv m O)
    (h₁ : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((Designated.Ref.obsA T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : CDer 𝒪 𝓔 Ax (.reg μ L r (((Designated.Ref.obsA T Γ m O).star Q₁.assn).star (Q₂.star F)) ε)) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star ((Designated.Ref.obsA T Γ m O).star F)))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) := by
  refine Proofs.CDer.par_of_join hlaw μ hΦ hent hP hP' h₁ h₂ (.conseq μ
    (CDer.joinObs μ (Q := Q₁.wk) (F := (Q₂.star F).wk) (m := m) (O := O) hb
      (hr.wk_reg hlaw (.base T.tid))) (entails_of_eq ?_))
  simp only [wk_star, obsA_wk]
  ac_rfl

end SSA.V2cf150ea.Ref
