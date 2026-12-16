module

public import Silmaril.SSA.KrishnaswamiValidity.Std.LeTEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Each rule that is used is a rule that is not `det` or `fix-unif`. -/
local macro "ok" : term => `(by decide)

theorem Graded.proof_lockL_valid : CValidReg9BA ltyTop (lockL (𝔸 := 𝔸)) AssnD16.top := by
  have d : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part ltyTop (lockL (𝔸 := 𝔸)) AssnD16.top (Fx.both Fx.nbOnly Fx.one)) :=
    Graded.CDerOn.conseq ok .part (Graded.CDerOn.newlock ok .part (R := lockE) (F := AssnD16.top)
      (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _) (Graded.exitL_der _))
      (entails_of_eqD16 (by rw [lockE, fml_emp_assnD16, emp_starD16]))
  exact Graded.CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax9BA h hv hv') d

theorem Graded.proof_lockLR_valid : CValidReg9BA ltyTop (lockLR (𝔸 := 𝔸)) AssnD16.top := by
  have H : Graded.ChoiceRules (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet) false :=
    Graded.choiceRules ok ok ok (fun _ _ => ok) ok ok ok ok ok ok ok ok
  have d : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part ltyTop (lockLR (𝔸 := 𝔸)) AssnD16.top (Fx.both Fx.nbOnly _)) :=
    Graded.CDerOn.conseq ok .part (Graded.CDerOn.newlock ok .part (R := lockE) (F := AssnD16.top)
      (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _)
      (Graded.CDerOn.choice H (Graded.exitL_der _) (Graded.exitR_der _)))
      (entails_of_eqD16 (by rw [lockE, fml_emp_assnD16, emp_starD16]))
  exact Graded.CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax9BA h hv hv') d

theorem Graded.proof_exitL_le_teq (P : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck]) :
    TEqAt9BA (ltyTop (𝔸 := 𝔸)).wk (CTm9BA.choice exitL (CTm9BA.choice exitL exitR))
      (CTm9BA.choice exitL exitR) P :=
  teqAt_le_choice_left equivariantD16 noInventD16 Heap.w1
    (Graded.CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
      (fun h hv hv' => teqAt_ax9BA h hv hv') (Graded.exitL_der P))
    (Graded.CDerOn.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
      (fun h hv hv' => teqAt_ax9BA h hv hv') (Graded.exitR_der P))

end

end Std

end SSA
