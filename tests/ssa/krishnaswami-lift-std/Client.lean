module

import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqExample.Thms
import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqPoolThr.Thms
import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqTEqCtx.Thms
import Silmaril.SSA.KrishnaswamiLift.SC.Std.SoundOrderEq.Thms
import Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms

/-! Silmaril clients of Neel Krishnaswami's *ssa-v2*, `lean/SSA/SC/Std` at
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.V2cf150ea.SC.Std.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The closed example has an initial state at the empty heap and lockset. -/
theorem initial :
    ((emp, Obs.obs ⊤ ∅) : LPart A (Heap A) (thr A).Fml) ∈
      (Designated.Ref.obsA (thr A) [] ⊤ ∅).sat PUnit.unit :=
  ⟨rfl, rfl⟩

/-- Obtain the run effect of returning seven from the two agreeing proofs. -/
theorem exitEffect :
    V4b3f8f5b.SC.CEffRegR lty7 (exit7 (𝔸 := A)) (Designated.Ref.obsA (thr A) [] ⊤ ∅) Fx.one :=
  (CDerOn.effR_agree_std (fun _ h => h.1.1.2 rfl) (fun _ h => h.2 rfl)
    (fun h => h.1.1.1.1 rfl) (fun h => h.1.1.1.2 rfl) (exit7_der (𝔸 := A))).2

/-- The heap-program equation at flag `true` also preserves possible stuckness.
The example's rule set excludes both rules requiring extra semantic laws. -/
theorem inPools :
    SSA.Pool.Fill.CtxEqR (model A).Mt (thr A).sem (regTy lty7 (Designated.Ref.obsA (thr A) [] ⊤ ∅))
      ∅ (regFill prog3) (regFill exit7) :=
  CEq.ctxEqR_std_seg (fun _ h => h.1.2 rfl) (fun h => (h.2.1 rfl).elim)
    (fun h => (h.2.2 rfl).elim) (V60339516.SC.Std.prog3_eq true)

/-- At flag `false` plug the same equation in any typed region context with no acquire₁. -/
theorem inRegions {R : Bool → SSA.Ref.CRuleD16 → Prop} (off : ∀ b, ¬ R b .acquire1)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ k} {P : CAssn (thr A) Γ}
    {C : CCtx (thr A) [] .nil (.arr (.base SSA.Std.SBase.val)) Γ ξ k .reg}
    (hC : V2cf150ea.Ref.CCtxDer (specs A).lift (eff A) (ax A) R lty7
      (Designated.Ref.obsA (thr A) [] ⊤ ∅) (.reg L C P)) :
    TEqAt L (C.plug prog3) (C.plug exit7) P :=
  CEq.teqAt_ctx_std_inner (fun _ h => h.1.2 rfl) off (V60339516.SC.Std.prog3_eq false) hC

/-- Allow eq-effect along with every rule except ro-inv and acquire₁. -/
abbrev rules (_ : Bool) (c : SSA.Ref.CRuleD16) := c ≠ .roInv ∧ c ≠ .acquire1

/-- Use the actual eq-effect rule to give alloc-free the effect of the constant exit. -/
theorem changeEffect :
    V60339516.Ref.CDerOn (specs A).lift (eff A) (ax A) rules
      (.reg .part lty7 prog3' (Designated.Ref.obsA (thr A) [] ⊤ ∅) Fx.one) := by
  have more : ∀ b c, Vff77e904.Ref.CRule.NoDetRoA1 c → rules b c :=
    fun _ _ h => ⟨h.2, h.1.1.2⟩
  have alloc := (prog3'_der (𝔸 := A)).mono more
  have ret := (exit7_der (𝔸 := A)).mono more
  refine .eqEffectReg (by decide) .part alloc ?_ ret
  exact .law (by decide) (Ty := fun _ => False) (.ax (ax.allocFree (SSA.Std.numTD16 7) exit7))
    (fun _ h => h.elim) alloc ret

/-- Interpret the new effect on the run order, without a determinism or uniformity premise. -/
theorem allocFreeEffect :
    V4b3f8f5b.SC.CEffRegR lty7 (prog3' (𝔸 := A)) (Designated.Ref.obsA (thr A) [] ⊤ ∅) Fx.one :=
  CDerOn.reg_effR_eq_std (fun _ h => h.2 rfl) (fun _ h => h.1 rfl) changeEffect

end SSA.V2cf150ea.SC.Std.Client
