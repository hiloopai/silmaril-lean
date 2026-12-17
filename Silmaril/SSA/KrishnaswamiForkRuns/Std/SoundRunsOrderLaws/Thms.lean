module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.SoundRunsOrderLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrderLaws.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std _root_.SSA.V4b3f8f5b.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The three laws by `ro` on the order, at a region, at the standard model.** -/
theorem poolRoLawsOrder_std : Ref.PoolRoLawsOrder (thr 𝔸) (eff 𝔸) :=
  Ref.poolRoLawsOrder roEndsTot_std poolRoLawsTrees_std

/-- **The laws at the equality of pools on runs, at the standard model, from the three laws of
`fork`.**  Every other law is a theorem: eleven laws of threads and locks, the three laws by `ro`,
the heap equations, the equations of `flip`, `observe`, `observe-discard`. -/
theorem satOrder_std_ofFork (hF : Ref.PoolForkLawsRuns (thr 𝔸) (eff 𝔸)) (b : Bool) :
    EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b :=
  Ref.satOrder_ofPool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    hF poolRoLawsOrder_std (poolInnerLawsRuns_std 𝔸) b

/-- **The laws hold of the equality of pools on runs, at the standard model.**  Each instance of a
law (`CLaw`) whose typing premises are valid on runs with the effect clause on the order, and whose
two sides are valid on runs, is an equation of the equality of pools on runs. -/
theorem satOrder_std_laws (b : Bool) : EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b :=
  satOrder_std_ofFork poolForkLawsRuns_std b

variable {R : Bool → CRuleD16 → Prop}
  (hDet : ∀ b, R b .det → EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
include hDet hU hRoT

/-- **The one soundness on runs, at the standard model, with the laws proved.**  A judgement
derivable with the rules `R`, with `eq-effect` or without: a typing of the partial mode is valid on
runs, one of the total mode is safe in the total mode, and each has the effect clause on the order
on runs; an equation, at either flag, holds of the equality of pools on runs.  No hypothesis on the
laws. -/
theorem CDerOn.soundOrder_std_laws {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.soundOrder_std (fun b _ => satOrder_std_laws b) hDet hU hRoT h

/-- **(T2) on runs at the standard model, with the laws proved**: an equation derived with the
rules `R`, at either flag, holds of the equality of pools on runs. -/
theorem CEq.sound_std_order_laws {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_order (fun b _ => satOrder_std_laws b) hDet hU hRoT h

/-- **(T1) on runs at the standard model, with the laws proved**: a region typed in the partial
mode is valid on runs and has the effect clause on the order on runs at its effect. -/
theorem CDerOn.reg_order_std_laws {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} (h : SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.reg_order_std (fun b _ => satOrder_std_laws b) hDet hU hRoT h

end SSA.V4b3f8f5b.SC.Std

namespace SSA.SC.Std
export _root_.SSA.V4b3f8f5b.SC.Std (poolRoLawsOrder_std satOrder_std_ofFork satOrder_std_laws)
end SSA.SC.Std

namespace SSA.SC.Std.CDerOn
export _root_.SSA.V4b3f8f5b.SC.Std.CDerOn (soundOrder_std_laws reg_order_std_laws)
end SSA.SC.Std.CDerOn

namespace SSA.SC.Std.CEq
export _root_.SSA.V4b3f8f5b.SC.Std.CEq (sound_std_order_laws)
end SSA.SC.Std.CEq
