module

public import Silmaril.SSA.KrishnaswamiRoTot.RA.ReadOnly.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.TotCl.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.RA.SafetyRunsTotCl

/-!
# Guarded RA soundness with both read-only rules

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/SafetyRunsTotCl.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC Nom SepAlg
open Vff77e904.Ref (CJudg CEffAlg)
open V5f8fd950.Ref (scTotCl)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Joint soundness with the law and determinism premises at the guarded SC closure. -/
theorem CDerOn.sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRule → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : V029ee33c.Ref.CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (raRunsTotClSafety R hSg) E :=
  Proofs.CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h

end SSA.V029ee33c.Ref

namespace SSA.V029ee33c.RAV

open Designated.SC.Std (poolEqRuns thr specs specs_valid ax)
open Vff77e904.SC.Std (eff)
open SSA.RAV (overT)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The standard model supplies the guarded laws and determinism. Full uniformity
is required only where the rule set enables it. -/
theorem sound_ra_std {Rl : Bool → Ref.CRule → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : Vff77e904.Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    j.SemIn (Ref.raRunsTotClSafety (overT 𝔸) specs_valid) fun _ => poolEqRuns 𝔸 :=
  (Ref.CJudg.semIn_raRunsTotCl (overT 𝔸) specs_valid).2 (V029ee33c.SC.Std.CDerOn.sound_std hU h)

end SSA.V029ee33c.RAV
