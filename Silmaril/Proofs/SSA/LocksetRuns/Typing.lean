module

public import Silmaril.SSA.SpecifiedRuns.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.Conc.EffSafe.Thms

/-!
# Transfer at the lockset-guarded typing rules

New Silmaril results for Neel Krishnaswami's `ssa-v2` at `e12336bd` and
`ba3d8769`. See the [guide](../../../../docs/ssa/ssa-v2/lockset-runs.md).
-/

public section

namespace SSA.LocksetRuns.Proofs

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

-- The change to roInv is the only extra premise at a single step.
private theorem eraseGuard {G : Specified.Ref.OpSpecs T} {X : CJudg T 𝓔 → Prop}
    {c : Ref.CRuleD16} {j : CJudg T 𝓔} (h : Lockset.Ref.CStep G 𝓔 Ax X c j) :
    Specified.Ref.CStep G 𝓔 Ax X c j := by
  cases h <;> (rule_by_tag SSA.Specified.Ref.CStep <;> assumption)

/-- Exact criterion on guarded derivations. The safety relation only needs
the read-only law with the premise appropriate to each mode. -/
theorem typing_iff (𝒮 : Specified.Ref.Safety.Moded T Sg.lift)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hRo : R false .roInv → ∀ μ, (𝒮.rel μ).RoInvAt Es μ) :
    (∀ j : CJudg T 𝓔, j.IsTy → Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R j →
      Specified.Ref.CJudg.SafeIn 𝒮 j ∧ j.Eff Es) ↔
      SpecifiedRuns.Transfer (Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R) R Es := by
  constructor
  · intro h
    exact ⟨fun hc h₀ he h₁ _ => (h _ (by trivial) (.eqEffectReg hc _ h₀ he h₁)).2,
      fun hc h₀ hM he h₁ _ => (h _ (by trivial) (.eqEffectLab hc _ h₀ hM he h₁)).2⟩
  · intro hk j hj h
    let M := SpecifiedRuns.ordinary 𝒮
    have ht : DesignatedRuns.TyMeaning M Es j := by
      refine Lockset.Ref.CDerOn.induction_step (motive := DesignatedRuns.TyMeaning M Es) ?_ h
      intro c k hc hs
      by_cases hr : c = .roInv
      · subst c
        cases hs with
        | roInv μ ih hro F' F hfree δ =>
          exact ⟨hRo hc μ ih.2.1 ih.2.2 hro hfree (𝓔.fx δ),
            (ih.2.2.roInv hW hL hro (𝓔.fx δ)).subEff (𝓔.fx_seq _ _)⟩
      exact SpecifiedRuns.typing_step M hE hI hW hL hS hG hk hc
        (fun he => (hr he).elim) (eraseGuard hs)
    cases j with
    | reg | lab => exact ht
    | eqReg | eqLab => exact hj.elim

/-- On runs the mode-specific read-only hypothesis follows from segment
effects. Inner transfer is needed only at guarded, derivable premises. -/
theorem runs_iff (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) :
    (∀ j : CJudg T 𝓔, j.IsTy → Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R j →
      Specified.Ref.CJudg.SafeIn (Specified.Ref.scRunsSafety hE hI hW hL hS) j ∧ j.Eff Es) ↔
      SpecifiedRuns.Transfer (Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R) R Es := by
  apply typing_iff _ hE hI hW hL hS hG
  intro _ μ
  cases μ with
  | part => exact scRuns_roInvAt hW hL .part
  | tot => exact SafeRel.RoInv.toAt (scTot_roInv hW) .tot

end SSA.LocksetRuns.Proofs
