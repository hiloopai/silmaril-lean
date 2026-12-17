module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqEff.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CEq.proof_sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (teqEq 𝔸) :=
  CDerOn.eq_sound_of equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff 𝔸)
      (eff_actValid 𝔸)) (teqEq 𝔸)
    sat_teqEq_inner (fun _ => keepsEff_teqEq) (fun _ => detSound_teqEq) (fun _ => unif_teqEq)
    (fun _ => EqSem.Unif.unifN unif_teqEq) h

end SC.Std

end SSA.RunOrder
