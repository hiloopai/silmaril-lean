module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrder.lean
   Revision 91606423ed9193770e48350c67aa21fd6071f21c.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸))
  (hLaw : ∀ b, R b .law → (poolEqRuns 𝔸).SatOrder (eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → (poolEqRuns 𝔸).DetSoundOrder)
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → (scTot (thr 𝔸)).RoInvAtR .tot)

include hDS hDF hLaw hDet hU hRoT

/-- Standard heap instance with the six remaining semantic premises explicit. -/
theorem CDerOn.soundOrder_std {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.SemOrder fun _ => poolEqRuns 𝔸 :=
  CDerOn.proof_sr_soundOrder_std hDS hDF hLaw hDet hU hRoT h

/-- A derived standard heap equation holds in the pool equality at either flag. -/
theorem CEq.sound_std_order {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.proof_sr_sound_std_order hDS hDF hLaw hDet hU hRoT h

/-- Extract partial region validity and run effects on the standard heap. -/
theorem CDerOn.reg_order_std {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.soundOrder_std hDS hDF hLaw hDet hU hRoT h

end
end SC.Std

end SSA.Designated

namespace SSA.SC.Std.CDerOn
export _root_.SSA.Designated.SC.Std.CDerOn (soundOrder_std reg_order_std)
end SSA.SC.Std.CDerOn

namespace SSA.SC.Std.CEq
export _root_.SSA.Designated.SC.Std.CEq (sound_std_order)
end SSA.SC.Std.CEq
