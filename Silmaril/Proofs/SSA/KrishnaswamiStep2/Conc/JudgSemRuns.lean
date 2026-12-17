module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.JudgSemRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSemRuns.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

theorem CJudg.SafeByThread.proof_safe {j : CJudg T 𝓔} (h : j.SafeByThread) : j.Safe := by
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

theorem CJudg.proof_safeIn_scRuns (j : CJudg T 𝓔) :
    j.SafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) ↔ j.Safe := by
  cases j with
  | reg μ L r P ε => cases μ <;> exact Iff.rfl
  | lab μ L t M => cases μ <;> exact Iff.rfl
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

end SafeIn

end Ref

end SSA.Vff77e904
