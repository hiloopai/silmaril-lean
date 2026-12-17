module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqTEqEff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.EqTEqEff

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqTEqEff.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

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

theorem CEq.sound_std_teq {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg false j)) : j.Holds (teqEq 𝔸) :=
  CEq.proof_sound_std_teq hA1 hEE h

theorem CEq.teqAt_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) : TEqAt L r r' P :=
  (ceqReg_ofTEq_iff_teqAt SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1).1
    (CEq.sound_std_teq (hEE := hEE) hA1 (j := .reg L r r' P) h)

theorem prog3_teq : TEqAt lty7 (prog3 (𝔸 := 𝔸)) exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.teqAt_std_inner (fun _ h => h.1.2 rfl) ⟨by decide, by decide⟩ (prog3_eq false)

end SC.Std

end SSA.Va743ddf4
