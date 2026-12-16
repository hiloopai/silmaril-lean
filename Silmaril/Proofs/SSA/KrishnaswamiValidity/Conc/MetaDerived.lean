module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaDerived.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaDerived.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

theorem Graded.CDer.proof_forkBoth (μ : Mode) {P Q : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ} {φ : Fx}
    {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Graded.CDer Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact .forkTotal hΦ hent hP (hP' rfl) hc hr
  | part =>
    refine .fork hΦ hent hP (.narrowReg .part hc (SubDD16.arr ?_ (Fx.le_refl φ))) hr
    exact Std.star_monoD16 (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (Std.entails_reflD16 _)

theorem Graded.CDer.proof_spawn (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P E : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ}
    {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T Γ ξ l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hE : ∀ γ, T.sem (E.at γ) = {emp})
    (hc : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit (obsAD16 T (.unit :: Γ) E.lv ∅) φ) c
      (((obsAD16 T Γ E.lv ∅).star P.assn).and Φ) εc))
    (hr : Graded.CDer Sg 𝓔 Ax (.reg μ L r F ε)) :
    Graded.CDer Sg 𝓔 Ax (.reg μ L (.spawn P E c r) (P.assn.star F)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq 𝓔.detachAny ε)))) := by
  have hd : Graded.CDer Sg 𝓔 Ax (.reg μ L.wk (.detach (.var .z) r.wk)
      ((handleD16 (.var .z) E.wk).star F.wk) (𝓔.wk (𝓔.seq 𝓔.detachAny ε))) :=
    .subEffectReg μ (.detach μ (fun γ pq h => by rw [FmlInD16.wk_at, hE] at h; exact h)
      (hr.wk_reg hlaw _)) (𝓔.detach_wk_le _ ε)
  have hc' : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) E.lv ∅).star E.wk.assn) φ) c
      (((obsAD16 T Γ E.lv ∅).star P.assn).and Φ) εc) := by
    rw [FmlInD16.assn_eq_emp (E := E.wk) fun γ => hE γ.1, Std.star_empD16]
    exact hc
  exact Graded.CDer.proof_forkBoth μ hΦ hent hP hP' hc' hd

theorem Graded.CDer.proof_par_of_join (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlInD16 T Γ}
    {P₂ Q₂ F Φ : CAssnD16 T Γ}
    {φ : Fx} {r₁ r₂ : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T Γ ξ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star F)).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty → Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((obsAD16 T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hj : Graded.CDer Sg 𝓔 Ax (.reg μ L.wk (.join (.var .z) r.wk)
      ((handleD16 (.var .z) Q₁.wk).star (Q₂.star F).wk) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))) :
    Graded.CDer Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) := by
  -- the exit of the second thread
  have hlam := Graded.CDer.lam μ (hj.wk_reg hlaw .unit)
  -- the second thread, with `⟨join(a)⟩ · ε` after its exit and `handle(a, Q₁) ∗ F` beside it
  have h₂' := Graded.CDer.frameReg μ (.thenReg μ (h₂.wk_reg hlaw (.base T.tid))
    (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε))) ((handleD16 (.var .z) Q₁.wk).star F.wk)
  have hsub : SubDD16
      (.arr .unit ((handleD16 (.var .z) Q₁.wk).star (Q₂.star F).wk).wk
        (𝓔.fx (𝓔.wk (A := .unit) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk (A := .base T.tid) ε)))))
      ((((LTyRD16.arr .unit Q₂.wk Fx.one : LTyRD16 T.parts Γ _).wk (A := .base T.tid)).seq
        (𝓔.fx (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))).star
          ((handleD16 (.var .z) Q₁.wk).star F.wk)) := by
    show SubDD16 (.arr .unit ((handleD16 (.var .z) Q₁.wk).wk.star (Q₂.wk.wk.star F.wk.wk)) _)
      (.arr .unit (Q₂.wk.wk.star ((handleD16 (.var .z) Q₁.wk).wk.star F.wk.wk))
        (Fx.one.both (𝓔.fx (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))))
    exact .arr (Std.entails_of_eqD16 (Std.star_left_commD16 _ _ _))
      ((𝓔.fx_wk _).trans (Fx.both_le_right _ _))
  have hs := Graded.CDer.sletReg μ hlam (.narrowReg μ h₂' hsub)
  refine Graded.CDer.proof_forkBoth μ hΦ hent hP hP' h₁ (.subEffectReg μ (.conseq μ hs ?_) (𝓔.joinT_wk_le _ ε₂ ε))
  exact Std.entails_of_eqD16 (Std.star_left_commD16 (handleD16 (.var .z) Q₁.wk) P₂.wk F.wk)

theorem Graded.CDer.proof_parObs (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlInD16 T Γ}
    {P₂ Q₂ F Φ : CAssnD16 T Γ}
    {φ : Fx} {r₁ r₂ : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).sat γ).Nonempty →
      Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (hb : Below Q₁.lv m O)
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((obsAD16 T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : Graded.CDer Sg 𝓔 Ax (.reg μ L r (((obsAD16 T Γ m O).star Q₁.assn).star (Q₂.star F)) ε)) :
    Graded.CDer Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F)))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) := by
  refine Graded.CDer.proof_par_of_join hlaw μ hΦ hent hP hP' h₁ h₂ (.conseq μ
    (Std.Graded.CDer.joinObs μ (Q := Q₁.wk) (F := (Q₂.star F).wk) (m := m) (O := O) hb
      (hr.wk_reg hlaw (.base T.tid))) (Std.entails_of_eqD16 ?_))
  simp only [Std.wk_starD16, Std.obsA_wkD16]
  ac_rfl

end Ref

end SSA
