module

import Silmaril.SSA.KrishnaswamiRAErasedRuns.Thms
import Silmaril.SSA.KrishnaswamiSharedRuns.Std.EqExample.Thms

/-! From Krishnaswami's standard soundness at the erased relation to an
actual framed history-heap triple. Both rule guards are checked. -/

namespace SSA.RAErasedRuns.Examples

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Ref (CRuleD16)
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Allocate a cell, free it and return 7. Use a partial typing. -/
theorem allocate_free :
    (RAV.overT N).PoolTripleV (St.init ((prog3' (𝔸 := N)).den ()).forget)
      ((RAV.overT N).upPre {emp})
      (RAV.plusR ((RAV.overT N).upQ
        (fun _ => exitPost ((Designated.Ref.obsA (thr N) _ ⊤ ∅).star post7) (Obs.obs ⊤ ∅)) ∅)) := by
  have h := SSA.RAV.sound_ra_order_runs_std_det (Rl := fun _ => CRuleD16.NoDetRo)
    (fun _ e => (e.1.2.2 rfl).elim) (fun _ e => (e.2 rfl).elim)
    (V014e1d3a.SC.Std.prog3'_der (𝔸 := N))
  apply triple_of_semInOrder (RAV.overT N) specs_valid h
  rintro _ rfl
  exact ⟨rfl, rfl⟩

open RunEffects.TotalInvariant

/-- G1 is valid in the author's new relation but fails native threadwise safety. -/
example : (SSA.Ref.raRuns (RAV.overT ℕ) T).ValidReg target parallel start ∧
    ¬ (raPart (RAV.overT ℕ) T).ValidReg target parallel start := by
  rw [raRuns_eq]
  exact g1 (RAV.overT ℕ)

end SSA.RAErasedRuns.Examples
