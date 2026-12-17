module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.LeTEqR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Le.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local macro "ok" : term => `(by decide)

theorem proof_exitL_der (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) := by
  unfold ltyTop exitL
  exact CDerOn.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun _ _ _ => trivial

theorem proof_exitR_der (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) := by
  unfold ltyTop exitR
  exact CDerOn.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun _ _ _ => trivial

theorem proof_lockL_valid : CValidReg ltyTop (lockL (𝔸 := 𝔸)) Assn.top := by
  have d : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetA1)
      (.reg .part ltyTop (lockL (𝔸 := 𝔸)) Assn.top (Fx.both Fx.nbOnly Fx.one)) :=
    CDerOn.conseq ok .part (CDerOn.newlock ok .part (R := lockE) (F := Assn.top)
      (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) (proof_exitL_der _))
      (entails_of_eq (by rw [lockE, fml_emp_assn, emp_star]))
  exact CDerOn.safe_any SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.1.2 rfl).elim) d

theorem proof_lockLR_valid : CValidReg ltyTop (lockLR (𝔸 := 𝔸)) Assn.top := by
  have H : ChoiceRules (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetA1) false :=
    choiceRules ok ok ok (fun _ _ => ok) ok ok ok ok ok ok ok ok
  have d : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetA1)
      (.reg .part ltyTop (lockLR (𝔸 := 𝔸)) Assn.top (Fx.both Fx.nbOnly _)) :=
    CDerOn.conseq ok .part (CDerOn.newlock ok .part (R := lockE) (F := Assn.top)
      (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _)
      (CDerOn.choice H (proof_exitL_der _) (proof_exitR_der _)))
      (entails_of_eq (by rw [lockE, fml_emp_assn, emp_star]))
  exact CDerOn.safe_any SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.1.2 rfl).elim) d

theorem proof_exitL_le_teq (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    TEqAt (ltyTop (𝔸 := 𝔸)).wk (CTm.choice exitL (CTm.choice exitL exitR))
      (CTm.choice exitL exitR) P :=
  teqAt_le_choice_left SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    (CDerOn.safe_any SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.1.2 rfl).elim) (proof_exitL_der P))
    (CDerOn.safe_any SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.1.2 rfl).elim) (proof_exitR_der P))

theorem proof_lockL_le_pool_not_teq :
    CEqReg (RunOrder.SC.Std.poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  Designated.Ref.le_newlock_poolR_not_teq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16 proof_lockL_valid
    proof_lockLR_valid (PUnit.unit : (model 𝔸).env []) ((emp : Part 𝔸 (Heap 𝔸) (SSA.Std.Fml 𝔸)), Obs.obs ⊤ ∅)
    trivial (SSA.Std.Body.mem_sem_emp.2 rfl)
    fun _ => ⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, Sum.inl_ne_inr, den_exitL _, den_exitR _⟩

end

end SC.Std

end SSA.Vff77e904
