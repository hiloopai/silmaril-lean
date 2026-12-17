module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqTEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqEff.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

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

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks, with
any rules: it holds of equality at a type. -/
theorem CEq.sound_std_teq {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg false j)) : j.Holds (teqEq 𝔸) :=
  CEq.proof_sound_std_teq hA1 h

/-- **An equation between regions of the standard model derived with no law of threads and
locks**, with any rules: the denotations of its two sides are equal at the type, at each part of
the precondition.  So both sides are valid (`TEqAt.valid_left`, `TEqAt.valid_right`). -/
theorem CEq.teqAt_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) : TEqAt L r r' P :=
  (ceqReg_ofTEq_iff_teqAt SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1).1
    (CEq.sound_std_teq hA1 (j := .reg L r r' P) h)

/-- (T2) on the equation of `SC/Std/EqExample.lean`: the two programs are equal at the type, at each
part of `obs(⊤, ∅)`. -/
theorem prog3_teq : TEqAt lty7 (prog3 (𝔸 := 𝔸)) exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.teqAt_std_inner (fun _ h => h.1.2 rfl) (prog3_eq false)

end SC.Std

end SSA.Vff77e904
