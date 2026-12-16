module

public import Silmaril.SSA.SpecifiedRuns.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.Conc.EffSafe.Thms
import Silmaril.Proofs.SSA.LocksetRuns.Typing

/-!
# Transfer at the lockset-guarded typing rules

New Silmaril results for Neel Krishnaswami's `ssa-v2` at `e12336bd` and
`ba3d8769`. See the [guide](../../../../docs/ssa/ssa-v2/lockset-runs.md).
-/

public section

namespace SSA.LocksetRuns

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- Exact criterion on guarded derivations. The safety relation only needs
the read-only law with the premise appropriate to each mode. -/
theorem typing_iff (𝒮 : Specified.Ref.Safety.Moded T Sg.lift)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hRo : R false .roInv → ∀ μ, (𝒮.rel μ).RoInvAt Es μ) :
    (∀ j : CJudg T 𝓔, j.IsTy → Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R j →
      Specified.Ref.CJudg.SafeIn 𝒮 j ∧ j.Eff Es) ↔
      SpecifiedRuns.Transfer (Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R) R Es :=
  Proofs.typing_iff 𝒮 hE hI hW hL hS hG hRo

/-- On runs the mode-specific read-only hypothesis follows from segment
effects. Inner transfer is needed only at guarded, derivable premises. -/
theorem runs_iff (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) :
    (∀ j : CJudg T 𝓔, j.IsTy → Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R j →
      Specified.Ref.CJudg.SafeIn (Specified.Ref.scRunsSafety hE hI hW hL hS) j ∧ j.Eff Es) ↔
      SpecifiedRuns.Transfer (Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R) R Es :=
  Proofs.runs_iff hE hI hW hL hS hG

/-- All guarded rules are allowed with the standard effects and typed input
axioms. Transport the derivation to the calculus of lifted specifications. -/
theorem typing_std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (ha : 𝓔.ActValid)
    (hx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    Specified.Ref.CJudg.SafeIn (Specified.Ref.scRunsSafety hE hI hW hL hS) j ∧
      j.Eff (EffSem.std hE hI hW hL) :=
  SpecifiedRuns.typing_std hE hI hW hL hS ha hx hj h.toSpecified

end SSA.LocksetRuns
