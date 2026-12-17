module

import Silmaril.SSA.PoolScripts.Thms
import Silmaril.SSA.Refinement.RunBind.Examples

namespace SSA.PoolScripts.Client

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg

noncomputable section

private abbrev M := (model ℕ).Mt
private abbrev F := (thr ℕ).Fml
private abbrev sem := (thr ℕ).sem
local instance : SepAlg (Part ℕ (Heap ℕ) F) := NomSepAlg.toSepAlg ℕ

open Refinement.RunBind.Example

/-- Cut a run that forks a fresh child, detaches its handle and returns its id
while the child is live. Any initial selection works. -/
example (keep : ℕ → Bool) (D : Finset ℕ) (t a : ℕ) (ht : t ∈ D) (ha : a ∉ D) :
    let σ := initial ℕ t
    let E := observer ℕ
    ∃ g w n v' d τ, Visible w D ∧
      Word M sem E (D, select keep σ, (others keep σ, g, .unit)) v' w n ∧
      JRel sem E (d, τ, .unit) v' ∧ a ∈ τ.pool.dom ∧ τ.out.val t = some (a, emp) := by
  obtain ⟨start, fits⟩ := starts ht
  have hv := valid (D := D)
  have sound := (hv.valid Heap.w1 (Finset.Subset.refl _) start (fun _ => rfl) fits).sound
  obtain ⟨g, _, finite, _⟩ := Standard.scripts keep (start.known hv.sup) sound
  obtain ⟨K, τ, hr, live, _, value⟩ := live_exit ht ha
  obtain ⟨w, n, v', d, vis, word, rel⟩ := (finite τ .unit).mp ⟨K, hr.reach⟩
  exact ⟨g, w, n, v', d, τ, vis, word, rel, live, value⟩

end

end SSA.PoolScripts.Client
