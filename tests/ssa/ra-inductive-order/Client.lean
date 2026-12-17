module

import Silmaril.SSA.RAInductiveOrder.Thms

/-! Derivable and semantic instances of Neel Krishnaswami's read-only rule. -/

namespace SSA.RAInductiveOrder.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std
open RunEffects.TotalInvariant RunEffects.Judgment
open scoped ProdAlg

local notation "R" => RAV.overT ℕ

-- Check the exact version of the semantic conclusion, with every rule enabled.
example {j : CJudg T (eff ℕ)} (d : Der j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (Specified.Ref.raSafety R specs_valid) (fun _ => poolEqRuns ℕ) j ∧
      j.RSafe R :=
  standard R d

example : (CJudg.eqReg (𝓔 := eff ℕ) true post parallel serial pre).RSafe R :=
  (standard R equation).2

-- The serial program restores every input, including subparts of the
-- framed invariant. The parallel program fails exactly this test.
private theorem serial_restores : Restores serial start := by
  intro γ q hq p f hj D hg hp E a w finish
  have ret : serial.den γ = Tree.ret () := by
    rw [serial, den_seq_wk]
    exact Tree.ret_bind _ _
  rw [ret, Tree.cut_ret] at finish
  obtain ⟨rfl, rfl, rfl⟩ := finish.of_ret
  exact ⟨(), rfl, rfl⟩

private theorem kept : Native R (.reg .part target serial start (Fx.one.both Fx.one)) :=
  typing_step R (Ax := ax ℕ)
    (.roInv .part (standard R linear).1 trivial inv .emp (fun _ => independent) Fx.one)
    trivial (fun _ => serial_restores)

private theorem fails (μ : Mode) :
    ¬ Native R (.reg μ target parallel start (Fx.one.both Fx.one)) ∧ ¬ Restores parallel start :=
  ⟨(bad_step R μ).2, not_restores⟩

-- The stronger contract admits a real input.
example (l : ℕ) : (RunEffects.TotalInvariant.cell l 0, Obs.obs ⊤ ∅) ∈ start.sat (.unit, l) :=
  admits l

end SSA.RAInductiveOrder.Example
