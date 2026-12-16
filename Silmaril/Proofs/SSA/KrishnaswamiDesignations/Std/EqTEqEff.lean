module

public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqEff.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_keepsEff_teqEq : (teqEq 𝔸).KeepsEff (effSem 𝔸) :=
  keepsEff_ofTEq equivariantD16 noInventD16 Heap.w1 localActD16

theorem proof_detSound_teqEq : (teqEq 𝔸).DetSound (effSem 𝔸) :=
  EqSem.ofTEq_detSound equivariantD16 noInventD16 Heap.w1 localActD16

theorem proof_unif_teqEq : (teqEq 𝔸).Unif := EqSem.ofTEq_unif equivariantD16 noInventD16 Heap.w1

theorem CEq.proof_sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (teqEq 𝔸) :=
  CDerOn.eq_sound_of equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff 𝔸)
      (eff_actValid 𝔸)) (teqEq 𝔸)
    sat_teqEq_inner (fun _ => proof_keepsEff_teqEq) (fun _ => proof_detSound_teqEq) (fun _ => proof_unif_teqEq)
    (fun _ => EqSem.Unif.unifN proof_unif_teqEq) h

end SC.Std

end SSA.Designated
