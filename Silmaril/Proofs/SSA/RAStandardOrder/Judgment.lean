module

public import Silmaril.SSA.KrishnaswamiSoundRuns.RA.SafetyInstOrder.Thms
public import Silmaril.SSA.RunEffectOrder.Thms

/-! Native release–acquire typing with SC run effects and equations.
Independent consequence of Neel Krishnaswami's RA-C and standard run calculus. -/

public section

namespace SSA.RAStandardOrder.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]

section General

variable {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T}
  (R : RAV.Over I.Mt Mem) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {E : Bool → SSA.SC.EqSemRuns T} {j : CJudg T 𝓔}

theorem native_iff :
    j.SemInOrder (Specified.Ref.raSafety R hs) E ↔
      j.SemOrder E ∧ (j.IsTy → j.RSafe R) := by
  have equiv : Specified.Ref.CJudg.SafeIn (Specified.Ref.raSafety R hs) j ↔ j.RSafe R :=
    (Specified.Ref.raSafety_safeIn_iff R hs j).trans (CJudg.rSafe_iff R j).symm
  constructor
  · intro h
    have valid := h.validOrder (Specified.Ref.raSafety_toRuns R hs)
    cases j with
    | reg | lab => exact ⟨valid, fun _ => equiv.mp h.1⟩
    | eqReg | eqLab => exact ⟨h, fun ht => ht.elim⟩
  · rintro ⟨h, hr⟩
    cases j with
    | reg | lab => exact ⟨equiv.mpr (hr trivial), h.2⟩
    | eqReg | eqLab => exact h

end General

/-- Krishnaswami's fork/join in (G1) refutes native read-only invariance
on arbitrary semantic premises, in each mode, even with a current view. -/
theorem not_roInvAtR {U : Type} [NomSepAlg ℕ U] (O : RAV.Over (model ℕ).Mt U) (μ : Mode) :
    ¬ ((Specified.Ref.raSafety (T := thr ℕ) O specs_valid).rel μ).toSafeRel.RoInvAtR μ := by
  intro law
  cases μ with
  | part =>
    apply RunEffects.TotalInvariant.not_threadwise_roInvAtR
    intro Γ ξ l L P J F r δ v e ro lf φ
    exact (raPart_validReg_sc O).mp (law ((raPart_validReg_sc O).mpr v) e ro lf φ)
  | tot =>
    apply RunEffects.TotalInvariant.not_roInvAtR
    intro Γ ξ l L P J F r δ v e ro lf φ
    exact (raTot_validReg_sc O).mp (law ((raTot_validReg_sc O).mpr v) e ro lf φ)

end SSA.RAStandardOrder.Proofs
