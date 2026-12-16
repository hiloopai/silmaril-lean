module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqEff.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem Graded.CEq.proof_sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA (thrD16 𝔸)}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (j.judgGraded false)) : j.Holds (teqEqD16 𝔸) :=
  Graded.CDerOn.eq_sound_of equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (Graded.EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff 𝔸) (Graded.eff_actValid 𝔸)) (teqEqD16 𝔸)
    Graded.sat_teqEq_inner (fun _ => keepsEff_teqEqD16) (fun _ => detSound_teqEq9BA) (fun _ => unif_teqEqD16)
    (fun _ => EqSemD16.Unif.unifN unif_teqEqD16) h

end Std

end SSA
