module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqPoolRLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolRoCut.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EqPoolRLaws.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

theorem CEq.poolEqAt_std_inner {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_iff.1 (CEq.sound_std_inner (hEE := hEE) hA1 (j := .reg L r r' P) h)

theorem prog3_pool_proved :
    CValidReg lty7 (prog3 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidReg lty7 (exit7 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      Designated.SC.PoolEqAtR (prog3 (𝔸 := 𝔸)) exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.poolEqAt_std_inner (fun _ h => h.1.2 rfl) ⟨by decide, by decide⟩ (prog3_eq false)

end SSA.V029ee33c.SC.Std
