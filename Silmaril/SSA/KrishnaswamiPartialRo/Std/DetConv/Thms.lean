module

public import Silmaril.SSA.KrishnaswamiStep2.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Std.SoundRunsOrderLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/DetConv.lean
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

section Sound

variable {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

include hU

/-- Standard SC soundness needs full uniformity only where its rule is enabled. -/
theorem CDerOn.sound_std {j : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) : j.Sem fun _ => poolEqRuns 𝔸 :=
  CDerOn.sound_std_ofConv Vb0560279.SC.Std.detConv_std hU h

/-- **(T2) on runs at the standard model, with the laws and the rule `det` proved.** -/
theorem CEq.sound_std {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_ofConv Vb0560279.SC.Std.detConv_std hU h

end Sound

end SC.Std

end SSA.V60339516
