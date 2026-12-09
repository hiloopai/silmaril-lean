module

import Silmaril.Wasm.Wax.Full.Conditions.BlockCertificate
meta import Silmaril.Wasm.Wax.Full.Conditions.BlockCertificate

namespace Silmaril.Wasm.Wax.Full.Conditions.BlockCertificateTests

private def boolInfo : VarInfo := { kind := .bool }
private def prefixVars : Vars := [("a", boolInfo)]
private def appended : String × VarInfo := ("b", boolInfo)
private def condB : Cond := .var (.noLoc "b")
private theorem cert : FixedOutcomeBlockCertificate prefixVars appended [] 0 [] [] := by
  constructor
  · rfl
  · intro k hk x r hx
    simp at hx

example :
    BlocksConstant
      (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
      [blockIndices prefixVars 0] := by
  exact blocksConstant_of_fixed_outcomes prefixVars appended [] 0 cert

example :
    greedyFrom (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
        [] (blockIndices prefixVars 0) =
    greedyFrom (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
        [] [combinations prefixVars * 0] := by
  exact greedy_block_of_fixed_outcomes prefixVars appended [] 0 [] cert

example : greedyFrom
    (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
    [] (blockIndices prefixVars 0) = ([[]], [0]) := by
  rw [greedy_block_of_fixed_outcomes prefixVars appended [] 0 [] cert]
  decide

private theorem certB : FixedOutcomeBlockCertificate prefixVars appended [condB] 1
    [("b", .bool true)] [true] := by
  constructor
  · rfl
  · intro k hk x r hx
    have hk' : k < 2 := by
      simpa [prefixVars, boolInfo, combinations, regions] using hk
    have hk'' : k = 0 ∨ k = 1 := by omega
    have hx' : x = "b" ∧ r = .bool true := by
      by_cases h : x == "b"
      · have hxeq : x = "b" := LawfulBEq.eq_of_beq h
        have hre : r = .bool true := by
          symm
          simpa [List.lookup_cons, h] using hx
        exact ⟨hxeq, hre⟩
      · simp [List.lookup_cons, h] at hx
    rcases hx' with ⟨rfl, rfl⟩
    rcases hk'' with rfl | rfl <;>
      decide

example : BlocksConstant
    (fun n => outcomes (prefixVars ++ [appended]) [condB]
      (decode (prefixVars ++ [appended]) n))
    [blockIndices prefixVars 1] := by
  exact blocksConstant_of_fixed_outcomes prefixVars appended [condB] 1 certB

example : greedyFrom
    (fun n => outcomes (prefixVars ++ [appended]) [condB]
      (decode (prefixVars ++ [appended]) n))
    [] (blockIndices prefixVars 1) =
    ([[true]], [2]) := by
  rw [greedy_block_of_fixed_outcomes prefixVars appended [condB] 1 [] certB]
  decide

example : greedyFrom
    (fun n => outcomes (prefixVars ++ [appended]) [condB]
      (decode (prefixVars ++ [appended]) n))
    [[true]] (blockIndices prefixVars 1) =
    ([[true]], []) := by
  rw [greedy_block_of_fixed_outcomes prefixVars appended [condB] 1 [[true]] certB]
  decide

example : greedyFrom
    (fun n => outcomes (prefixVars ++ [appended]) [] (decode (prefixVars ++ [appended]) n))
    [[]] (blockIndices prefixVars 0) = ([[]], []) := by
  rw [greedy_block_of_fixed_outcomes prefixVars appended [] 0 [[]] cert]
  decide

end Silmaril.Wasm.Wax.Full.Conditions.BlockCertificateTests
