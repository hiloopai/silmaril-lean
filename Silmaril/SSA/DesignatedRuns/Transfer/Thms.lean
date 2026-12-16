module

public import Silmaril.SSA.DesignatedRuns.Transfer.Defs
import Silmaril.Proofs.SSA.DesignatedRuns.Transfer

/-!
# Effect transfer in direct SC typing

Neel Krishnaswami's `ssa-v2`, `SC/Conc/Sound.lean` and `SoundRuns.lean`.
The typing cases below adapt his proof of `CDerOn.soundIn`. The separation
of effect transfer and the characterization are new. See the
[guide](../../../../docs/ssa/ssa-v2/designated-runs.md).
-/

public section

namespace SSA.DesignatedRuns

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- A single designated rule preserves safety and segment effects on typings
given the semantic premises. The two effect-equality rules require a separate
transfer argument. Only the read-only rule requires invariance. -/
theorem typing_step (𝒮 : Safety.Moded T Sg)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    {c : Ref.CRuleD16} {j : CJudg T 𝓔}
    (hRo : c = .roInv → ∀ μ, (𝒮.rel μ).RoInv Es)
    (hReg : c ≠ .eqEffectReg) (hLab : c ≠ .eqEffectLab)
    (h : CStep Sg 𝓔 Ax (TyMeaning 𝒮 Es) c j) : TyMeaning 𝒮 Es j :=
  Proofs.typing_step 𝒮 hE hI hW1 hL hSg hG hRo hReg hLab h

/-- In any moded safety relation with the read-only clause, soundness of
all derivable typings (safety and effect) is equivalent to inner effect
transfer at the two equality rules. No transfer to SC is required. -/
theorem typing_iff (𝒮 : Safety.Moded T Sg)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInv Es) :
    (∀ j : CJudg T 𝓔, j.IsTy → CDerOn Sg 𝓔 Ax R j → j.SafeIn 𝒮 ∧ j.Eff Es) ↔
      Transfer Sg 𝓔 Ax R Es :=
  Proofs.typing_iff 𝒮 hE hI hW hL hS hG hRo

/-- Characterize typing soundness for K3 with segment effects. The induction
uses run validity in partial mode and SC total safety in total mode. -/
theorem runs_iff (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) :
    (∀ j : CJudg T 𝓔, j.IsTy → CDerOn Sg 𝓔 Ax R j →
      j.SafeIn (scRunsSafety hE hI hW hL hS) ∧ j.Eff Es) ↔ Transfer Sg 𝓔 Ax R Es :=
  Proofs.runs_iff hE hI hW hL hS hG

end SSA.DesignatedRuns
