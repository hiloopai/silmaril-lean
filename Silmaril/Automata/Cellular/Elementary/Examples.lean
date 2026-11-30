module

import Silmaril.Automata.Cellular.Elementary.Thms
meta import Silmaril.Automata.Cellular.Elementary.Defs

/-! Kernel-checked computations and an evaluator regression for elementary cellular automata. -/

open Silmaril.Automata.Cellular.Elementary

private def singleCell : Config := fun site => site == 0

private def rowString (cells : List Bool) : String :=
  String.ofList (cells.map fun cell => if cell then '1' else '0')

example : ruleOfNat 0 = some 0 ∧ ruleOfNat 255 = some 255 ∧ ruleOfNat 256 = none := by
  decide

-- Read the published Rule 110 table from 111 down through 000.
example : rowString ([7, 6, 5, 4, 3, 2, 1, 0].map fun i =>
    rule110.val.testBit i) = "01101110" := by decide

example : ruleNumber (fun left center right =>
    (center || right) && !(left && center && right)) = rule110 := by decide

-- The first seven Rule 110 rows from a single live cell, at sites −6 through 2.
example : (List.range 7).map (fun time =>
    rowString (observe (localRule rule110) time singleCell (-6) 9)) =
      ["000000100", "000001100", "000011100", "000110100",
       "001111100", "011000100", "111001100"] := by decide

-- A literal initial row at sites −4 through 4 yields sites −2 through 2.
#guard evolveWindow (localRule rule110) 2
    [false, false, false, false, true, false, false, false, false] =
      [true, true, true, false, false]

-- Rules 170 and 240 copy the right and left neighbors respectively.
example : rowString (observe (localRule 170) 2 singleCell (-3) 7) = "0100000" ∧
    rowString (observe (localRule 240) 2 singleCell (-3) 7) = "0000010" := by decide

-- Rule 1 alternates the uniform all-zero and all-one configurations.
example : (List.range 3).map (fun time =>
    rowString (observe (localRule 1) time (fun _ => false) (-1) 3)) =
      ["000", "111", "000"] := by decide

example : evolveWindow (localRule 255) 2 [false, false, false, false] = [] := by decide
example : observe (localRule 255) 2 singleCell (-1) 0 = [] := by decide
