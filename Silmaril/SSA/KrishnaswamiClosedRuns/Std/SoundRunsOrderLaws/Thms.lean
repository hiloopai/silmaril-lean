module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetOrder.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Std/SoundRunsOrderLaws.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9, section Conv.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-sound-order-converse.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : Bool → CRuleD16 → Prop}
  (hC : Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
include hC hU hRoT

/-- Standard soundness with the laws proved and (C) supplying the determinacy rule. -/
theorem CDerOn.soundOrder_std_laws_ofConv {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.soundOrder_std_laws (fun _ _ => detSoundOrder_std hC) hU hRoT h

/-- Equations derived at either flag hold for the standard equality of pools on runs. -/
theorem CEq.sound_std_order_laws_ofConv {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_order_laws (fun _ _ => detSoundOrder_std hC) hU hRoT h

omit hC

/-- Silmaril's specialization to the standard heap. Only full uniformity
and total read-only invariance remain, each for flags enabling its rule. -/
theorem CDerOn.soundOrder_std_ofUnif_ofRoInv {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.soundOrder_std_laws_ofConv Pool.DetConv.standard hU hRoT h

/-- The equation specialization, with (C) proved and both remaining rule guards explicit. -/
theorem CEq.sound_std_order_ofUnif_ofRoInv {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_order_laws_ofConv Pool.DetConv.standard hU hRoT h

omit hU hRoT

/-- Soundness from a derivation alone when full uniformity and read-only
invariance are disabled. Name-preserving uniformity, choice absorption,
the laws and both effect replacement rules can all remain enabled. -/
theorem CDerOn.soundOrder_std_of_noFixUnif_of_noRoInv
    (noU : ∀ b, ¬ R b .fixUnif) (noRo : ∀ b, ¬ R b .roInv) {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.soundOrder_std_ofUnif_ofRoInv (fun b r => (noU b r).elim) (fun b r => (noRo b r).elim) h

/-- The corresponding equation holds at either flag, without a separate
validity or model-soundness hypothesis. -/
theorem CEq.sound_std_order_of_noFixUnif_of_noRoInv
    (noU : ∀ b, ¬ R b .fixUnif) (noRo : ∀ b, ¬ R b .roInv) {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_order_ofUnif_ofRoInv (fun b r => (noU b r).elim) (fun b r => (noRo b r).elim) h

end SSA.V4b3f8f5b.SC.Std
