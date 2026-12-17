module

public import Silmaril.SSA.KrishnaswamiPartialRo.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.SoundRunsOrder.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/SoundRunsOrderLaws.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63` and
`8d3c3398f1c98f48710238068c37b3059f4703a8`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Sound

variable {R : Bool → CRule → Prop}
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif) (hRT : ¬ R false .roInvTot)

include hDet hU hRT

theorem CDerOn.sound_std_ofDet_lvl {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : TotalMode.Ref.CJudg.SemLvl (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.sound_std_ofLaws_lvl (fun b _ => Vff77e904.SC.Std.satOrder_std_laws b) hDet hU hRT h

theorem CEq.sound_std_ofDet {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_ofLaws (fun b _ => Vff77e904.SC.Std.satOrder_std_laws b) hDet hU hRT h

theorem CDerOn.reg_std_ofDet {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.reg_std_ofLaws (fun b _ => Vff77e904.SC.Std.satOrder_std_laws b) hDet hU hRT h

end Sound

section Conv

variable {R : Bool → CRule → Prop}
  (hC : V4b3f8f5b.SC.Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif) (hRT : ¬ R false .roInvTot)

include hC hU hRT

theorem CDerOn.sound_std_ofConv_lvl {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : TotalMode.Ref.CJudg.SemLvl (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.sound_std_ofDet_lvl (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU hRT h

theorem CEq.sound_std_ofConv {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_ofDet (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU hRT h

end Conv

end SSA.V029ee33c.SC.Std

namespace SSA.V8d3c3398.SC.Std

/-! The level-reading statements retain their hypotheses under explicit names. -/

alias CDerOn.reg_std_ofDet_lvl := SSA.V029ee33c.SC.Std.CDerOn.reg_std_ofDet

alias CEq.sound_std_ofConv_lvl := SSA.V029ee33c.SC.Std.CEq.sound_std_ofConv

alias CEq.sound_std_ofDet_lvl := SSA.V029ee33c.SC.Std.CEq.sound_std_ofDet

end SSA.V8d3c3398.SC.Std
