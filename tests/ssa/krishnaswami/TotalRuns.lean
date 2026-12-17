module

import Silmaril.SSA.KrishnaswamiTotalRuns.Thms
import Silmaril.SSA.KrishnaswamiSharedRuns.Std.EqExample.Thms

/-! Neel Krishnaswami's *ssa-v2*, total runs §9. Compare the two infinite-step
tests and transfer a closed total triple for an actual heap program. -/

namespace SSA.TotalRuns.Examples

private def stopped : Sys Unit where
  step _ _ := False
  move _ _ _ := False
  bot _ := True

/-- Bottom at the start witnesses the combined test without any transition. -/
theorem immediate : stopped.StepsInf () ∧ ¬ InfSteps stopped () := by
  refine ⟨(stepsInf_iff _ _).2 (.inl ⟨(), .refl _, trivial⟩), ?_⟩
  rintro ⟨I, h, next⟩
  obtain ⟨_, _, _, step, _⟩ := next _ h
  exact step

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Ref (CRuleD16)
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Select total mode in Krishnaswami's proof for the direct exit. -/
private theorem direct :
    RunOrder.Ref.CDerOn (specs N).lift (eff N) (ax N) (fun _ => CRuleD16.NoDetRo)
      (.reg .tot lty7 exit7 (Designated.Ref.obsA (thr N) [] ⊤ ∅) Fx.one) := by
  unfold exit7 lty7 post7
  refine V014e1d3a.Ref.CDerOn.exit (fun _ h => h) .tot _ (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

/-- The new author theorem applies directly at the reduced rule set. -/
theorem reduced_rules (b : Bool) :
    (model N).Mt.withSched.TripleTotal (run (St.init ((prog3 (𝔸 := N)).den ()).forget))
      {emp} (Machine.plus (exitPostT (post7 (𝔸 := N)))) := by
  apply SSA.SC.Std.CDerOn.run_tripleTotal_below_std_noRo (R := fun _ => CRuleD16.NoDetRo)
    (fun _ h => h.1.2.2 rfl) (fun _ h => h.2 rfl) (V014e1d3a.SC.Std.prog3_eq_noRo b) direct
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-- The earlier version of the equation allows roInv. Its permission set
differs from the one used to type the upper program. -/
theorem different_rules (b : Bool) :
    (model N).Mt.withSched.TripleTotal (run (St.init ((prog3 (𝔸 := N)).den ()).forget))
      {emp} (Machine.plus (exitPostT (post7 (𝔸 := N)))) := by
  apply standard_below (RunOrder.SC.Std.prog3_eq b) direct
  rintro _ rfl
  exact ⟨rfl, rfl⟩

end SSA.TotalRuns.Examples
