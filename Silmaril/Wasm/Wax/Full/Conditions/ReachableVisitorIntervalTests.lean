module

import Silmaril.Wasm.Wax.Full.Conditions.TraversalInvariant
import Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChild
meta import Silmaril.Wasm.Wax.Full.Conditions.TraversalInvariant
meta import Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChild

namespace Silmaril.Wasm.Wax.Full.Conditions.ReachableVisitorIntervalTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

private def boolInfo : VarInfo := { kind := .bool }
private def prefixVars : Vars := [("a", boolInfo)]
private def appended : String × VarInfo := ("b", boolInfo)
private def vars : Vars := prefixVars ++ [appended]
private def condB : Cond := .var (.noLoc "b")
private def initial : SearchState := { seen := {}, out := #[], leaves := 0 }

private theorem blockFalseCertificate :
    FixedOutcomeBlockCertificate prefixVars appended [condB] 0
      [("b", .bool false)] [false] := by
  apply fixedOutcomeBlockCertificate_of_production_digit prefixVars appended [condB] 0
    [false]
  · decide
  · decide
  · rfl

private theorem blockTrueCertificate :
    FixedOutcomeBlockCertificate prefixVars appended [condB] 1
      [("b", .bool true)] [true] := by
  apply fixedOutcomeBlockCertificate_of_production_digit prefixVars appended [condB] 1
    [true]
  · decide
  · decide
  · rfl

private theorem blockFalse_outcome (k : Nat) (hk : k < combinations prefixVars) :
    outcomes vars [condB] (decode vars (k + combinations prefixVars * 0)) = [false] := by
  exact fixed_outcomes_append_block prefixVars appended [condB] 0 blockFalseCertificate k
    (List.mem_range.mpr hk)

private theorem blockTrue_outcome (k : Nat) (hk : k < combinations prefixVars) :
    outcomes vars [condB] (decode vars (k + combinations prefixVars * 1)) = [true] := by
  exact fixed_outcomes_append_block prefixVars appended [condB] 1 blockTrueCertificate k
    (List.mem_range.mpr hk)

private theorem block_order (d : Nat) (hd : d < (regions boolInfo).length) :
    (List.range (combinations prefixVars)).map
        (fun k => decode vars (k + combinations prefixVars * d)) =
      (List.range (combinations prefixVars)).map
        (fun k => decode prefixVars k ++
          [("b", (regions boolInfo)[d]!)]) := by
  apply List.map_congr_left
  intro k hk
  simpa [vars, prefixVars, appended] using
    (decode_append_digit prefixVars appended k d (List.mem_range.mp hk) hd)

private theorem block_false_order :
    (List.range (combinations prefixVars)).map
        (fun k => decode vars (k + combinations prefixVars * 0)) =
      [decode vars 0, decode vars 1] := by
  rw [block_order 0 (by decide)]
  decide

private theorem block_true_order :
    (List.range (combinations prefixVars)).map
        (fun k => decode vars (k + combinations prefixVars * 1)) =
      [decode vars 2, decode vars 3] := by
  rw [block_order 1 (by decide)]
  decide

private theorem firstFalse_extends :
    Config.Extends [("b", .bool false)]
      (decode vars (combinations prefixVars * 0)) := by
  apply config_extends_production_digit prefixVars appended 0 0
  · decide
  · decide
  · decide

private theorem firstFalse_is_production_representative :
    fillFirst prefixVars.reverse [("b", .bool false)] =
      decode vars (combinations prefixVars * 0) := by
  decide

private theorem firstTrue_extends :
    Config.Extends [("b", .bool true)]
      (decode vars (combinations prefixVars * 1)) := by
  apply config_extends_production_digit prefixVars appended 0 1
  · decide
  · decide
  · decide

private theorem firstTrue_is_production_representative :
    fillFirst prefixVars.reverse [("b", .bool true)] =
      decode vars (combinations prefixVars * 1) := by
  decide

private theorem production_root_node_equation :
    visit vars [condB] 10 10 vars.reverse [] initial =
      match visit vars [condB] 10 10 prefixVars.reverse
          [("b", .bool false)] initial with
      | .error e => .error e
      | .ok st' =>
        visit.visitRegions vars [condB] 10 10 "b" prefixVars.reverse
          [Region.bool true] [] st' := by
  apply visit_unknown_root_first_child prefixVars appended [condB] 10 10 [] initial
    (Region.bool false) [Region.bool true]
  · decide
  · rfl

/- The production root call selects `b = false` first and leaves the parent
configuration unchanged while `visitRegions` handles the remaining `b` region.
The existing block arithmetic identifies the two descendant intervals as
`[0, 1]` and `[2, 3]`. The certificates establish their fixed outcomes and
the extension theorem establishes their first representatives. -/
theorem production_bool_node_interval :
    (visit vars [condB] 10 10 vars.reverse [] initial =
      match visit vars [condB] 10 10 prefixVars.reverse
          [("b", .bool false)] initial with
      | .error e => .error e
      | .ok st' =>
        visit.visitRegions vars [condB] 10 10 "b" prefixVars.reverse
          [Region.bool true] [] st') ∧
    blockIndices prefixVars 0 = [0, 1] ∧
    blockIndices prefixVars 1 = [2, 3] ∧
    (∀ n ∈ blockIndices prefixVars 0, n < combinations vars) ∧
    (∀ n ∈ blockIndices prefixVars 1, n < combinations vars) ∧
    (List.range (combinations prefixVars)).map
        (fun k => decode vars (k + combinations prefixVars * 0)) =
      [decode vars 0, decode vars 1] ∧
    (List.range (combinations prefixVars)).map
        (fun k => decode vars (k + combinations prefixVars * 1)) =
      [decode vars 2, decode vars 3] ∧
    (∀ k < combinations prefixVars,
      outcomes vars [condB] (decode vars (k + combinations prefixVars * 0)) = [false]) ∧
    (∀ k < combinations prefixVars,
      outcomes vars [condB] (decode vars (k + combinations prefixVars * 1)) = [true]) ∧
    fillFirst prefixVars.reverse [("b", .bool false)] =
      decode vars (combinations prefixVars * 0) ∧
    fillFirst prefixVars.reverse [("b", .bool true)] =
      decode vars (combinations prefixVars * 1) ∧
    Config.Extends [("b", .bool false)]
      (decode vars (combinations prefixVars * 0)) ∧
    Config.Extends [("b", .bool true)]
      (decode vars (combinations prefixVars * 1)) := by
  refine ⟨production_root_node_equation, by decide, by decide, ?_, ?_,
    block_false_order, block_true_order, ?_, ?_,
    firstFalse_is_production_representative,
    firstTrue_is_production_representative, firstFalse_extends, firstTrue_extends⟩
  · exact blockIndices_valid prefixVars appended 0 (by decide)
  · exact blockIndices_valid prefixVars appended 1 (by decide)
  · intro k hk
    exact blockFalse_outcome k hk
  · intro k hk
    exact blockTrue_outcome k hk

-- This guard checks the same real production call, including the ordered first
-- representatives and the two fixed outcome keys. It does not reconstruct a
-- `SearchState` equality theorem.
#guard match visit vars [condB] 10 10 vars.reverse [] initial with
  | .ok st => st.out.toList == [decode vars (combinations prefixVars * 0),
      decode vars (combinations prefixVars * 1)] && st.leaves == 2 &&
      st.seen.contains [false] && st.seen.contains [true]
  | _ => false

end Silmaril.Wasm.Wax.Full.Conditions.ReachableVisitorIntervalTests
