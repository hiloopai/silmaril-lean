module

public import Silmaril.SSA.KrishnaswamiRevised.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_keepsEff_teqEqD16 : (teqEqD16 𝔸).KeepsEff (effSemD16 𝔸) :=
  keepsEff_ofTEqD16 equivariantD16 noInventD16 Heap.w1 localActD16

theorem proof_detSound_teqEqD16 : (teqEqD16 𝔸).DetSound (effSemD16 𝔸) :=
  EqSemD16.ofTEq_detSound equivariantD16 noInventD16 Heap.w1 localActD16

theorem proof_unif_teqEqD16 : (teqEqD16 𝔸).Unif := EqSemD16.ofTEq_unif equivariantD16 noInventD16 Heap.w1

theorem CEqD16.proof_sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJD16 (thrD16 𝔸)}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (j.judg false)) : j.Holds (teqEqD16 𝔸) :=
  CDerOnD16.eq_sound_of equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (EffGensD16.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (effD16 𝔸)) (teqEqD16 𝔸)
    sat_teqEq_innerD16 (fun _ => proof_keepsEff_teqEqD16) (fun _ => proof_detSound_teqEqD16) (fun _ => proof_unif_teqEqD16)
    (fun _ => EqSemD16.Unif.unifN proof_unif_teqEqD16) h

end Std

end SSA
