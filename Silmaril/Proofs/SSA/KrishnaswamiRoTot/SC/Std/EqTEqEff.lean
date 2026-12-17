module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqExample.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EqTEqEff.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CEq.proof_sound_std_teq {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg false j)) : j.Holds (teqEq 𝔸) :=
  CDerOn.eq_sound_of equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (Vff77e904.SC.EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff 𝔸)
      (Vff77e904.SC.Std.eff_actValid 𝔸)) (teqEq 𝔸)
    Vff77e904.SC.Std.sat_teqEq_inner (fun b h => (hA1 b h).elim) (fun _ => keepsEff_teqEq) hEE (fun _ => detSound_teqEq)
    (fun _ => unif_teqEq)
    (fun _ => EqSem.Unif.unifN unif_teqEq) h

end SSA.V029ee33c.SC.Std
