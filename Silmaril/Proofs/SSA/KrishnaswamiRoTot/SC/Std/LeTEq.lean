module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.Le.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/LeTEq.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (equivariantD16 noInventD16 localActD16 SBase Fml)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_exitL_der (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) := by
  unfold ltyTop exitL
  exact CDerOn.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun _ _ _ => trivial

theorem proof_exitR_der (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) := by
  unfold ltyTop exitR
  exact CDerOn.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun _ _ _ => trivial

theorem proof_lockL_valid : CValidReg ltyTop (lockL (𝔸 := 𝔸)) Assn.top := by
  have d : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetA1)
      (.reg .part ltyTop (lockL (𝔸 := 𝔸)) Assn.top (Fx.both Fx.nbOnly Fx.one)) :=
    CDerOn.conseq (by decide) .part (CDerOn.newlock (by decide) .part (R := lockE) (F := Assn.top)
      (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) (proof_exitL_der _))
      (entails_of_eq (by unfold lockE; rw [fml_emp_assn, emp_star]))
  exact CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.1.2 rfl).elim) ⟨by decide, by decide⟩ d

theorem proof_lockLR_valid : CValidReg ltyTop (lockLR (𝔸 := 𝔸)) Assn.top := by
  have H : V029ee33c.Ref.ChoiceRules (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetA1) false :=
    choiceRules (by decide) (by decide) (by decide) (fun _ _ => (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetA1)
      (.reg .part ltyTop (lockLR (𝔸 := 𝔸)) Assn.top (Fx.both Fx.nbOnly _)) :=
    CDerOn.conseq (by decide) .part (CDerOn.newlock (by decide) .part (R := lockE) (F := Assn.top)
      (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _)
      (CDerOn.choice H (proof_exitL_der _) (proof_exitR_der _)))
      (entails_of_eq (by unfold lockE; rw [fml_emp_assn, emp_star]))
  exact CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.1.2 rfl).elim) ⟨by decide, by decide⟩ d

theorem proof_exitL_le_teq (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    TEqAt (ltyTop (𝔸 := 𝔸)).wk (CTm.choice exitL (CTm.choice exitL exitR))
      (CTm.choice exitL exitR) P :=
  teqAt_le_choice_left equivariantD16 noInventD16 Heap.w1
    (CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
      (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.1.2 rfl).elim) ⟨by decide, by decide⟩ (proof_exitL_der P))
    (CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
      (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.1.2 rfl).elim) ⟨by decide, by decide⟩ (proof_exitR_der P))

theorem proof_lockL_le_pool_not_teq :
    CEqReg (RunOrder.SC.Std.poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  Designated.Ref.le_newlock_poolR_not_teq equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 proof_lockL_valid
    proof_lockLR_valid (PUnit.unit : (model 𝔸).env []) ((emp : Part 𝔸 (Heap 𝔸) (Fml 𝔸)), Obs.obs ⊤ ∅)
    trivial (SSA.Std.Body.mem_sem_emp.2 rfl)
    fun _ => ⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, Sum.inl_ne_inr, den_exitL _, den_exitR _⟩

end

end SSA.V029ee33c.SC.Std
