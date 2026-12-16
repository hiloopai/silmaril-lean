module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqExample.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqEff.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_detSound_teqEq9BA : (teqEqD16 𝔸).DetSound9BA (effSemD16 𝔸) :=
  EqSemD16.ofTEq_detSound9BA equivariantD16 noInventD16 Heap.w1 localActD16

theorem CEq9BA.proof_sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA (thrD16 𝔸)}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (j.judg false)) : j.Holds (teqEqD16 𝔸) :=
  CDerOn9BA.eq_sound_of equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (EffGens9BA.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (eff9BA 𝔸)) (teqEqD16 𝔸)
    sat_teqEq_inner9BA (fun _ => keepsEff_teqEqD16) (fun _ => proof_detSound_teqEq9BA) (fun _ => unif_teqEqD16)
    (fun _ => EqSemD16.Unif.unifN unif_teqEqD16) h

end Std

end SSA
