module

public import Silmaril.SSA.KrishnaswamiPartialRo.Std.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/DetOrder.lean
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

theorem CDerOn.sound_std_ofLaws_ofConv {R : Bool → CRuleD16 → Prop}
    (hC : V4b3f8f5b.SC.Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) b)
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) :
    j.Sem fun _ => poolEqRuns 𝔸 :=
  CDerOn.sound_std_ofLaws hLaw (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU h

end SC.Std

end SSA.V60339516
