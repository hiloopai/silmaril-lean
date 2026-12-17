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

example : Infs M sem (quiet.test {0}) {0} pool (quiet.atPos {0} 0) ∧ ¬quiet.marked := by
  constructor
  · have hp : Play M sem quiet {0} (fun π => ∀ a ∈ ({0} : Finset ℕ), π a = a)
        (fun _ => ({0}, pool)) (fun _ => 1) := by
      refine ⟨rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ?_⟩
      intro i _
      simpa [quiet, Line.rename] using pass
    exact hp.inf (fun _ => trivial)
  · intro h
    obtain ⟨_, _, _, hm⟩ := h 0
    cases hm

end

end SSA.PoolScripts.Client
