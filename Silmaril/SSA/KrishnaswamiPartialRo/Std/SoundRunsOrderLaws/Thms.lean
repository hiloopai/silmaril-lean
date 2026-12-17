module

public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Std.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrderLaws.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V60339516

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.V60339516.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

export _root_.SSA.Vff77e904.SC.Std (poolRoLawsOrder_std satOrder_std_ofFork satOrder_std_laws)

section Sound

variable {R : Bool → CRuleD16 → Prop}
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

include hDet hU

theorem CDerOn.sound_std_ofDet {j : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) : j.Sem fun _ => poolEqRuns 𝔸 :=
  CDerOn.sound_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU h

/-- **(T2) on runs at the standard model, with the laws proved**: an equation derived with the
rules `R`, at either flag, holds of the equality of pools on runs. -/
theorem CEq.sound_std_ofDet {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU h

/-- **(T1) on runs at the standard model, with the laws proved**: a region typed in the partial
mode is valid on runs and has the effect clause on the order on runs at its effect. -/
theorem CDerOn.reg_std_ofDet {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  CDerOn.reg_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU h

end Sound

section Conv

variable {R : Bool → CRuleD16 → Prop}
  (hC : V4b3f8f5b.SC.Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

include hC hU

/-- Standard soundness under the determinacy converse and enabled full uniformity. -/
theorem CDerOn.sound_std_ofConv {j : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) : j.Sem fun _ => poolEqRuns 𝔸 :=
  CDerOn.sound_std_ofDet (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU h

/-- **(T2) on runs at the standard model, with the laws proved and `det` from `Pool.DetConv`.** -/
theorem CEq.sound_std_ofConv {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_ofDet (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU h

end Conv

end SC.Std

end SSA.V60339516
