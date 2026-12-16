module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EffStd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqEff.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.Specified.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CEq.proof_sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (teqEq 𝔸) :=
  CDerOn.eq_sound_of equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff 𝔸)
      (eff_actValid 𝔸)) (teqEq 𝔸)
    sat_teqEq_inner (fun _ => keepsEff_teqEq) (fun _ => detSound_teqEq) (fun _ => unif_teqEq)
    (fun _ => EqSem.Unif.unifN unif_teqEq) h

end SC.Std

end SSA.Specified
