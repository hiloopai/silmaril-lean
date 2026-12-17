module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/DetOrder.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The one soundness on runs at the standard model, with the converse for a tree with `det` for
the rule `det`.** -/
theorem CDerOn.sound_std_ofLaws_ofConv {R : Bool → CRuleD16 → Prop}
    (hC : V4b3f8f5b.SC.Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {j : CJudg (thr 𝔸) (eff 𝔸)} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.Sem fun _ => poolEqRuns 𝔸 :=
  CDerOn.sound_std_ofLaws hLaw (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU hRoT h

end SC.Std

end SSA.Vff77e904
