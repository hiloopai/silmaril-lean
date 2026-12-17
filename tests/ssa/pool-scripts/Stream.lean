module

import Silmaril.SSA.PoolScripts.Thms

namespace SSA.PoolScripts.Client

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg

noncomputable section

private abbrev M := (model ℕ).Mt
private abbrev F := (thr ℕ).Fml
private abbrev sem := (thr ℕ).sem
local instance : SepAlg (Part ℕ (Heap ℕ) F) := NomSepAlg.toSepAlg ℕ

/-- Repeated quiet unmarked moves in the original environment.
The script marks every read to ensure the whole stream is read. -/
private def quiet : Script ℕ (Heap ℕ) F ℕ :=
  ⟨fun _ => emp, fun _ => ⟨∅, ∅, .quiet, some false⟩, fun _ => True⟩

private abbrev pool : Cfg ℕ (model ℕ).sig (Heap ℕ) F ℕ :=
  Cfg.closed 0 (Tree.ret 0) emp

private theorem pass :
    Pass M sem ({0}, pool) emp ⟨∅, ∅, .quiet, some false⟩ ({0}, pool) emp := by
  have hf : FitsAt sem pool emp emp := fitsAt_closed (join_emp _)
  refine ⟨_, _, .refl, hf, .quiet rfl, ⟨_, hf⟩, Finset.disjoint_empty_left _, ?_⟩
  change {0} = {0} ∪ ∅ ∪ supp (emp : Heap ℕ)
  rw [supp_emp, Finset.union_empty, Finset.union_empty]

private abbrev fixes := fun π : FinPerm ℕ => ∀ a ∈ ({0} : Finset ℕ), π a = a

private theorem play : Play M sem quiet {0} fixes (fun _ => ({0}, pool)) (fun _ => 1) := by
  refine ⟨rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro i _
  simpa [quiet, Line.rename] using pass

example : Infs M sem (quiet.test {0}) {0} pool (quiet.atPos {0} 0) ∧ ¬quiet.marked := by
  refine ⟨play.inf (fun _ => trivial), fun h => ?_⟩
  obtain ⟨_, _, _, hm⟩ := h 0
  cases hm

/-- Each finite prefix consists of marked reads of the test, even if the
recorded environment never emits a progress mark. -/
example (n : ℕ) :
    PoolTraces.History.Along M sem (quiet.test {0}) (quiet.history {0} fixes n)
      ({0}, pool, quiet.atPos {0} 0) ({0}, pool, quiet.atPos {0} n) ∧
    ∀ e ∈ quiet.history {0} fixes n, e.mark = true := by
  have hv : Visible quiet {0} :=
    ⟨fun π _ => NomSepAlg.smul_emp π, fun _ _ => Finset.Subset.refl _,
      fun _ _ => Finset.Subset.refl _, fun _ _ π _ => NomSepAlg.smul_emp π,
      fun _ _ π _ => MvLbl.smul_quiet π⟩
  have hr := play.reach (n := n) (fun _ _ => trivial)
  rw [one_smul] at hr
  refine ⟨(reach_literal_iff hv).mp hr, fun e he => ?_⟩
  obtain ⟨_, _, rfl⟩ := Script.mem_history.mp he
  rfl

end

end SSA.PoolScripts.Client
