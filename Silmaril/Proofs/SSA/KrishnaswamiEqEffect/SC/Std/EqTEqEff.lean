module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqTEqEff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqTEqEff.lean`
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

theorem CEq.proof_sound_std_teq {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg false j)) : j.Holds (teqEq 𝔸) :=
  CDerOn.eq_sound_of SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid
    (Vff77e904.SC.EffGens.std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (Vff77e904.SC.Std.eff 𝔸)
      (eff_actValid 𝔸)) (teqEq 𝔸)
    sat_teqEq_inner (fun b h => (hA1 b h).elim) (fun _ => keepsEff_teqEq) hEE (fun _ => detSound_teqEq)
    (fun _ => unif_teqEq)
    (fun _ => EqSem.Unif.unifN unif_teqEq) h

end SC.Std

end SSA.Va743ddf4
