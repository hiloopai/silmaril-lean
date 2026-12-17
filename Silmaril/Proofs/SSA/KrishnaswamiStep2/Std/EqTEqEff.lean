module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqEff.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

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

theorem CEq.proof_sound_std_teq {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg false j)) : j.Holds (teqEq 𝔸) :=
  CDerOn.eq_sound_of SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid
    (EffGens.std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff 𝔸)
      (eff_actValid 𝔸)) (teqEq 𝔸)
    sat_teqEq_inner (fun b h => (hA1 b h).elim) (fun _ => keepsEff_teqEq) (fun _ => detSound_teqEq)
    (fun _ => unif_teqEq)
    (fun _ => EqSem.Unif.unifN unif_teqEq) h

end SC.Std

end SSA.Vff77e904
