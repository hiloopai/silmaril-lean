module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.JudgSemRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSemRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

theorem JudgRunsProofs.CJudg.Safe.safeRuns {j : CJudg T 𝓔} (h : j.Safe) : j.SafeRuns := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact fun γ => scPart_validAt_runs (h γ)
    | tot => exact h
  | lab μ L t M =>
    cases μ with
    | part => exact fun γ e => scPart_validAt_runs (h γ e)
    | tot => exact h
  | eqReg b L r r' P =>
    exact ⟨fun γ => scPart_validAt_runs (h.1 γ), fun γ => scPart_validAt_runs (h.2 γ)⟩
  | eqLab b L t t' M =>
    exact ⟨fun γ e => scPart_validAt_runs (h.1 γ e), fun γ e => scPart_validAt_runs (h.2 γ e)⟩

section SafeIn

variable {Sg : Specs I.toInterpretation}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

theorem JudgRunsProofs.CJudg.safeIn_scRuns (j : CJudg T 𝓔) :
    SSA.Specified.Ref.CJudg.SafeIn (SSA.Specified.Ref.scRunsSafety hE hI hW1 hL hSg) j ↔ j.SafeRuns := by
  cases j with
  | reg μ L r P ε => cases μ <;> exact Iff.rfl
  | lab μ L t M => cases μ <;> exact Iff.rfl
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

end SafeIn

end SSA.Designated.Ref
