module

import Silmaril.SSA.StagePrefix.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import all tests.ssa.«stage-prefix».Heap
import all tests.ssa.«stage-link».Boundary
import all tests.ssa.«stage-link».Suffix
import all tests.ssa.«stage-link».Binding

/-! Begin with a live public round in Neel Krishnaswami's SC heap.
Returning feedback is a pool step. It does not collect the result. -/

namespace SSA.Pool.StagePrefix.Example

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev live : Point S E Unit := (D, publicRound, shut.2.2)

private theorem dropped : publicRound.dropThr 0 = idle := by
  have he : (publicRound.pool.erase 0) = FMap.empty := by
    apply FMap.ext_val
    funext t
    by_cases eq : t = 0
    · subst t
      exact FMap.val_erase_self _ _
    · rw [FMap.val_erase_of_ne _ eq]
      exact FMap.val_single_of_ne eq _
  change (⟨Tbl.nil, publicRound.pool.erase 0, FMap.empty, FMap.empty, emp⟩ :
    Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Z) = idle
  rw [he]

theorem returns : P.step live shut := by
  have fits : FitsAt Std.Fml.sem publicRound emp emp := fitsAt_one (join_emp (emp : Heap ℕ))
  have part : H.part shut.2.2 = emp := LzSt.shown_start _ _ _
  have ret : publicRound.pool.val 0 = some (Tree.ret (.inr ()), emp) := FMap.val_single_self _ _
  have step : P.step live
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), (publicRound.dropThr 0).putOut 0 (.inr ()) emp, shut.2.2) :=
    EStep.mk (M := M) (part := H.part) (q := shut.2.2) (z := (emp : R))
      (part.symm ▸ fits) (.ret ret) (Finset.disjoint_empty_left _)
  simp only [dropped, supp_emp, Finset.union_empty] at step
  exact step

theorem liveBranches : P.Inf live ∧ P.Reach live ready ∧
    (sys M Std.Fml.sem H).move ready false (flagged src true) ∧
    (sys M Std.Fml.sem H).Inf (flagged src true) := by
  have path : P.Reach live shut := .step returns
  exact ⟨.of_reach path stays, path.trans (.move (tick false)), takes, suffix⟩

/-- Consume the public API starting at the live thread and recover the
unrestricted infinite run or a genuine first collection. -/
theorem projectOrTake (d : Z → Code Y) :
    (sys M Std.Fml.sem (SSA.Vc314fd3e.SC.Pool.Env.goOn M Std.Fml.sem E F d)).Inf (beside live) ∨
    ∃ w a v, P.Reach live w ∧ (sys M Std.Fml.sem H).move w a v ∧
      v.2.1.out.dom ≠ w.2.1.out.dom ∧ (sys M Std.Fml.sem H).Inf v := by
  have h := before_sim.inf rfl liveBranches.1
  rcases first_collection d (show AtStart live from rfl) rfl h with ⟨_, inf⟩ | hit
  · exact .inl (before_sim.inf rfl inf)
  obtain ⟨w, a, v, path, _, _, m, hi, _, t, z, p, tk, _, _, _, _, _, _, mv, _⟩ := hit
  exact .inr ⟨w, a, v, path, m, (out_changed mv).mpr ⟨t, z, p, tk, rfl⟩, hi⟩

end
end SSA.Pool.StagePrefix.Example
