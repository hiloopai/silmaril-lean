module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolRoCut.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqPoolRoCut.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CEq.proof_sound_std_of_thr {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (Vff77e904.SC.Std.eff 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg true j)) : j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  CDerOn.eq_sound_pool_thr_seg SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun b h => (hA1 b h).elim) hEE
    (fun _ => sat_poolEq_of_thr hThr) hDet hU h

end SC.Std

end SSA.Va743ddf4
