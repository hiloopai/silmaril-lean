module

import Silmaril.Automata.Cellular.Elementary.Rule110.Thms

open Silmaril.Automata.Cellular.Elementary
open Silmaril.Automata.Cellular.Elementary.Rule110

private def sample : InitialRow where
  coreStart := -2
  leftTail := ⟨[true, false, true], by decide⟩
  core := [false, true, true, false]
  rightTail := ⟨[false, false, true, true], by decide⟩

private def rowString (cells : List Bool) : String :=
  String.ofList (cells.map fun cell => if cell then '1' else '0')

-- Both seams and several copies of each tail, from −9 through 6.
example : rowString (observe (localRule rule110) 0 sample.toConfig (-9) 16) =
    "1101101011000110" := by decide

-- The full initial light cones are on the left, on the right, and across both seams.
example : rowString (observe (localRule rule110) 2 sample.toConfig (-8) 4) = "0000" ∧
    rowString (observe (localRule rule110) 2 sample.toConfig 4 5) = "01110" ∧
    rowString (observe (localRule rule110) 2 sample.toConfig (-3) 7) = "0001011" := by decide

example : rowString (window (evolve (localRule rule110) 2 sample.toConfig) (-3) 7) =
    "0001011" := by
  rw [← observe_correct]
  decide

-- An empty core gives the seam directly to the right tail.
example : rowString (window ({ sample with core := [] } : InitialRow).toConfig (-3) 5) =
    "10011" := by decide

example : observe (localRule rule110) 2 sample.toConfig (-1) 0 = [] := by decide

-- The observation samples negative ether sites as well as nonnegative ones.
example : ([0, 1, 7] : List Nat).map (fun time =>
    rowString (observe (localRule rule110) time ether (-5) 14)) =
      ["11111000100110", "10001001101111", "11111000100110"] := by decide
