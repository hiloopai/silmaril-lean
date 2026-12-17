module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolRLaws.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqPoolRLaws.lean`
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}

theorem CEq.poolEqAt_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_iff.1 (CEq.sound_std_inner (hEE := hEE) hA1 (j := .reg L r r' P) h)

theorem prog3_pool_proved :
    CValidReg lty7 (prog3 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidReg lty7 (exit7 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      Designated.SC.PoolEqAtR (prog3 (𝔸 := 𝔸)) exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.poolEqAt_std_inner (fun _ h => h.1.2 rfl) ⟨by decide, by decide⟩ (prog3_eq false)

end SC.Std

end SSA.Va743ddf4
