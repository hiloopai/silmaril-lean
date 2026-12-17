module

import Silmaril.SSA.KrishnaswamiRAEndRuns.Thms
import Silmaril.SSA.KrishnaswamiSharedRuns.Std.EqExample.Thms

/-! Neel Krishnaswami, *ssa-v2*, total runs §5.2 at `ccc6d3b1`.
Use the native scheduler theorem for both modes of the standard heap. -/

namespace SSA.RAEndRuns.Examples

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Ref (CRuleD16)
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N]

/-- The partial typing of the program that allocates, frees and returns 7
gives a native triple at every current input view and compatible frame. -/
theorem allocate_free :
    (RAV.overT N).PoolTripleV (St.init ((prog3' (𝔸 := N)).den ()).forget)
      ((RAV.overT N).upPre {emp})
      (RAV.plusR ((RAV.overT N).upQ
        (fun _ => exitPost ((Designated.Ref.obsA (thr N) _ ⊤ ∅).star post7) (Obs.obs ⊤ ∅)) ∅)) := by
  apply SSA.RAV.run_triple_runs_std_noRo (Rl := fun _ => CRuleD16.NoDetRo)
    (fun _ h => h.1.2.2 rfl) (fun _ h => h.2 rfl) (V014e1d3a.SC.Std.prog3'_der (𝔸 := N))
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-- Returning 7 directly gives back the full observation required by total mode. -/
theorem direct :
    (RAV.overT N).PoolTripleTotalV (St.init ((exit7 (𝔸 := N) (Γ := [])).den ()).forget)
      ((RAV.overT N).upPre {emp})
      (RAV.plusR ((RAV.overT N).upQ (fun _ => exitPostT (post7 (𝔸 := N))) ∅)) := by
  have d : RunOrder.Ref.CDerOn (specs N).lift (eff N) (ax N) (fun _ => CRuleD16.NoDetRo)
      (.reg .tot lty7 exit7 (Designated.Ref.obsA (thr N) [] ⊤ ∅) Fx.one) := by
    unfold exit7 lty7 post7
    refine V014e1d3a.Ref.CDerOn.exit (fun _ h => h) .tot _ (Fx.le_refl _) fun γ q hq => ?_
    refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
    lg_simp
    rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
    exact ⟨rfl, rfl⟩
  apply SSA.RAV.run_tripleTotal_runs_std_det (Rl := fun _ => CRuleD16.NoDetRo)
    (fun _ e => (e.1.2.2 rfl).elim) (fun _ e => (e.2 rfl).elim) d
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-- The reproofs give the historical statements with the view at the exit. -/
example : @Vccc6d3b1.RAV.RInv.exitsN_avoid = @SSA.RAV.RInv.exitsN_avoid9BA := rfl
example : @Vccc6d3b1.RAV.RInv.exits_avoid = @SSA.RAV.RInv.exits_avoid9BA := rfl
example : @Vccc6d3b1.SC.Pool.can_base_parts = @SSA.SC.Pool.can_base_parts := rfl

end SSA.RAEndRuns.Examples
