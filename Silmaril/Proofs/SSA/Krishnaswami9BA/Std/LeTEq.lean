module

public import Silmaril.SSA.Krishnaswami9BA.Std.LeTEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/LeTEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Each rule that is used is a rule that is not `det` or `fix-unif`. -/
local macro "ok" : term => `(by decide)

theorem proof_lockL_valid : CValidReg9BA ltyTop (lockL (𝔸 := 𝔸)) AssnD16.top := by
  have d : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part ltyTop (lockL (𝔸 := 𝔸)) AssnD16.top (Fx.both Fx.nbOnly Fx.one)) :=
    CDerOn9BA.conseq ok .part (CDerOn9BA.newlock ok .part (R := lockE) (F := AssnD16.top)
      (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _) (exitL_der _))
      (entails_of_eqD16 (by rw [lockE, fml_emp_assnD16, emp_starD16]))
  exact CDerOn9BA.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') d

theorem proof_lockLR_valid : CValidReg9BA ltyTop (lockLR (𝔸 := 𝔸)) AssnD16.top := by
  have H : ChoiceRules (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet) false :=
    choiceRules ok ok ok (fun _ _ => ok) ok ok ok ok ok ok ok ok
  have d : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part ltyTop (lockLR (𝔸 := 𝔸)) AssnD16.top (Fx.both Fx.nbOnly _)) :=
    CDerOn9BA.conseq ok .part (CDerOn9BA.newlock ok .part (R := lockE) (F := AssnD16.top)
      (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _)
      (CDerOn9BA.choice H (exitL_der _) (exitR_der _)))
      (entails_of_eqD16 (by rw [lockE, fml_emp_assnD16, emp_starD16]))
  exact CDerOn9BA.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') d

theorem proof_exitL_le_teq (P : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck]) :
    TEqAt9BA (ltyTop (𝔸 := 𝔸)).wk (CTm9BA.choice exitL (CTm9BA.choice exitL exitR))
      (CTm9BA.choice exitL exitR) P :=
  teqAt_le_choice_left equivariantD16 noInventD16 Heap.w1
    (CDerOn9BA.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
      (fun h hv hv' => teqAt_ax9BA h hv hv') (exitL_der P))
    (CDerOn9BA.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
      (fun h hv hv' => teqAt_ax9BA h hv hv') (exitR_der P))

theorem proof_lockL_le_pool_not_teq :
    CEqReg9BA (poolEqD16 𝔸) ltyTop (CTm9BA.choice lockL lockLR) lockLR AssnD16.top ∧
      ¬ CEqReg9BA (teqEqD16 𝔸) ltyTop (CTm9BA.choice lockL lockLR) lockLR AssnD16.top :=
  le_newlock_pool_not_teq equivariantD16 noInventD16 Heap.w1 localActD16 proof_lockL_valid proof_lockLR_valid
    (PUnit.unit : (modelD16 𝔸).env []) ((emp : Part 𝔸 (Heap 𝔸) (Fml 𝔸)), Obs.obs ⊤ ∅) trivial
    (Body.mem_sem_emp.2 rfl)
    fun _ => ⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, Sum.inl_ne_inr, den_exitL _, den_exitR _⟩

end

end Std

end SSA
