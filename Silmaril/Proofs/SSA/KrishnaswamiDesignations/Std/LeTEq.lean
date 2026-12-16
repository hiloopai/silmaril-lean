module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.LeTEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Each rule that is used is a rule that is not `det` or `fix-unif`. -/
local macro "ok" : term => `(by decide)

theorem proof_lockL_valid : CValidReg ltyTop (lockL (𝔸 := 𝔸)) Assn.top := by
  have d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part ltyTop (lockL (𝔸 := 𝔸)) Assn.top (Fx.both Fx.nbOnly Fx.one)) :=
    CDerOn.conseq ok .part (CDerOn.newlock ok .part (R := lockE) (F := Assn.top)
      (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) (exitL_der _))
      (entails_of_eq (by rw [lockE, fml_emp_assn, Ref.emp_star]))
  exact CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') d

theorem proof_lockLR_valid : CValidReg ltyTop (lockLR (𝔸 := 𝔸)) Assn.top := by
  have H : ChoiceRules (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet) false :=
    choiceRules ok ok ok (fun _ _ => ok) ok ok ok ok ok ok ok ok
  have d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part ltyTop (lockLR (𝔸 := 𝔸)) Assn.top (Fx.both Fx.nbOnly _)) :=
    CDerOn.conseq ok .part (CDerOn.newlock ok .part (R := lockE) (F := Assn.top)
      (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _)
      (CDerOn.choice H (exitL_der _) (exitR_der _)))
      (entails_of_eq (by rw [lockE, fml_emp_assn, Ref.emp_star]))
  exact CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') d

theorem proof_exitL_le_teq (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    TEqAt (ltyTop (𝔸 := 𝔸)).wk (CTm.choice exitL (CTm.choice exitL exitR))
      (CTm.choice exitL exitR) P :=
  teqAt_le_choice_left equivariantD16 noInventD16 Heap.w1
    (CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
      (fun h hv hv' => teqAt_ax h hv hv') (exitL_der P))
    (CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
      (fun h hv hv' => teqAt_ax h hv hv') (exitR_der P))

theorem proof_lockL_le_pool_not_teq :
    CEqReg (poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  le_newlock_pool_not_teq equivariantD16 noInventD16 Heap.w1 localActD16 proof_lockL_valid proof_lockLR_valid
    (PUnit.unit : (model 𝔸).env []) ((emp : Part 𝔸 (Heap 𝔸) (Fml 𝔸)), Obs.obs ⊤ ∅) trivial
    (Body.mem_sem_emp.2 rfl)
    fun _ => ⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, Sum.inl_ne_inr, den_exitL _, den_exitR _⟩

end

end SC.Std

end SSA.Designated
