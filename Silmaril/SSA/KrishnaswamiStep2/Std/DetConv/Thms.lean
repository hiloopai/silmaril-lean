module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrderLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/DetConv.lean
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

section Sound

variable {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)

include hU hRoT

/-- **The one soundness on runs, at the standard model, with the laws and the rule `det` proved.**
What is left as a hypothesis: `fix-unif` for every map, `ro-inv` in the total mode. -/
theorem CDerOn.sound_std {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : j.Sem fun _ => poolEqRuns 𝔸 :=
  CDerOn.sound_std_ofConv Vb0560279.SC.Std.detConv_std hU hRoT h

/-- **(T2) on runs at the standard model, with the laws and the rule `det` proved.** -/
theorem CEq.sound_std {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_ofConv Vb0560279.SC.Std.detConv_std hU hRoT h

end Sound

end SC.Std

end SSA.Vff77e904
