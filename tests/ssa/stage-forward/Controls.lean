module

import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Progress.Defs
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-forward».Active
import all tests.ssa.«stage-forward».Left
import all tests.ssa.«stage-link».Binding

/-! Distinguish the two forward outcomes on Neel Krishnaswami's standard heap. -/

namespace SSA.Pool.StageForward.Client

open Nom SepAlg
open SSA.Pool.StageLink.Binding (D S M R lib old E J J₀)
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

/-- Exercise the reader at an active boundary without any universal move or preservation premise. -/
theorem activeAdvance :
    (sys M Std.Fml.sem E).Inf (D, full false, ()) ∨
      StageReader.AfterMark M Std.Fml.sem E Heap.dom J₀ J ∅ ∅ (body false) (body false) id
        D 0 (D, full false, ()) :=
  advance (boundary false) (hyp false) (compare false) subset_rfl hj back zero inside
    (fun _ n pos => ⟨n, le_rfl, launch n pos⟩)

/-- The active condition is genuinely false for the exiting loop. -/
theorem active_iff (d : Bool) : Active M Std.Fml.sem lib 0 (D, full d, old) ↔ d = false := by
  cases d
  · exact ⟨fun _ => rfl, fun _ => active⟩
  · exact ⟨fun h => (left h).elim, fun h => nomatch h⟩

-- These are type controls, not impossibility claims about the gated observer.
example : (sys M Std.Fml.sem E).Inf (D, full true, ()) := by
  fail_if_success
    have _ : StageReader.BatchProgress M Std.Fml.sem E Heap.dom J₀ J ∅ ∅ (body true) (body true) id
      D 0 (D, full true, ()) := externalMarks
  fail_if_success
    have _ : Launch M Std.Fml.sem E Heap.dom ∅ J (body false) id D Tbl.nil 0 0 emp none old 0 :=
      launch 0 (by decide)
  exact externalMarks

end
end SSA.Pool.StageForward.Client
