module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetOrder.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Std.AxAgreeRuns.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Std.EqPoolRunsRo.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolRunsTot.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrderLaws.lean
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

/-- **The three laws by `ro` on the order, at a region, at the standard model.** -/
theorem poolRoLawsOrder_std : PoolRoLawsOrder (thr 𝔸) (eff 𝔸) :=
  poolRoLawsOrder roEndsTot_std poolRoLawsTrees_std

/-- **The laws at the equality of pools on runs, at the standard model, from the three laws of
`fork`.**  Every other law is a theorem: eleven laws of threads and locks, the three laws by `ro`,
the heap equations, the equations of `flip`, `observe`, `observe-discard`. -/
theorem satOrder_std_ofFork (hF : PoolForkLawsRuns (thr 𝔸) (eff 𝔸)) (b : Bool) :
    SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b :=
  satOrder_ofPool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 hF poolRoLawsOrder_std
    (V4b3f8f5b.SC.Std.poolInnerLawsRuns_std 𝔸) b

/-- **The laws hold of the equality of pools on runs, at the standard model.**  Each instance of a
law (`CLaw`) whose typing premises are valid on runs with the effect clause on the order, and whose
two sides are valid on runs, is an equation of the equality of pools on runs. -/
theorem satOrder_std_laws (b : Bool) : SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b :=
  satOrder_std_ofFork poolForkLawsRuns_std b

section Sound

variable {R : Bool → CRuleD16 → Prop}
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)

include hDet hU hRoT

theorem CDerOn.sound_std_ofDet {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : j.Sem fun _ => poolEqRuns 𝔸 :=
  CDerOn.sound_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU hRoT h

/-- **(T2) on runs at the standard model, with the laws proved**: an equation derived with the
rules `R`, at either flag, holds of the equality of pools on runs. -/
theorem CEq.sound_std_ofDet {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU hRoT h

/-- **(T1) on runs at the standard model, with the laws proved**: a region typed in the partial
mode is valid on runs and has the effect clause on the order on runs at its effect. -/
theorem CDerOn.reg_std_ofDet {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.reg_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU hRoT h

end Sound

section Conv

variable {R : Bool → CRuleD16 → Prop}
  (hC : V4b3f8f5b.SC.Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)

include hC hU hRoT

/-- **The one soundness on runs, at the standard model, with the laws proved and `det` from
`Pool.DetConv`.**  What is left as a hypothesis: the converse for `det` on trees (`Pool.DetConv`),
`fix-unif` for every map, `ro-inv` in the total mode. -/
theorem CDerOn.sound_std_ofConv {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : j.Sem fun _ => poolEqRuns 𝔸 :=
  CDerOn.sound_std_ofDet (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU hRoT h

/-- **(T2) on runs at the standard model, with the laws proved and `det` from `Pool.DetConv`.** -/
theorem CEq.sound_std_ofConv {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.sound_std_ofDet (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU hRoT h

end Conv

end SC.Std

end SSA.Vff77e904
