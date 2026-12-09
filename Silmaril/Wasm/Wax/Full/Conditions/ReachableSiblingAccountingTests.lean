module

import Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting
meta import Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting

namespace Silmaril.Wasm.Wax.Full.Conditions.ReachableSiblingAccountingTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

private def boolInfo : VarInfo := { kind := .bool }
private def vars : Vars := [("a", boolInfo), ("b", boolInfo)]
private def condA : Cond := .var (.noLoc "a")
private def configFalse : Config := [("a", .bool false), ("b", .bool false)]
private def configTrue : Config := [("a", .bool true), ("b", .bool false)]

-- The actual visit checks the exact premises used below and the representative order.
#guard match visit vars [condA] 10 10 [("a", boolInfo)]
    [("b", .bool false)] { seen := {}, out := #[], leaves := 0 } with
  | .ok st => st.leaves == 2 && st.out.toList == [configFalse, configTrue] &&
      st.seen.contains [false] && st.seen.contains [true]
  | _ => false

private theorem child_fixed_seen (st : SearchState)
    (hFalse : st.seen.contains [false] = true)
    (hTrue : st.seen.contains [true] = true) :
    ∀ r ∈ [Region.bool false, Region.bool true],
      ∃ v, fixedOutcomes [condA] [("a", r), ("b", .bool true)] = some v ∧
        st.seen.contains [if (r == .bool true) = true then true else false] = true := by
  intro r hr
  have hr' : r = .bool false ∨ r = .bool true := by simpa using hr
  rcases hr' with rfl | rfl
  · exact ⟨[false], by simp [fixedOutcomes, condA, evalPartial, Partial.isKnown,
      Partial.value!, Located.noLoc], hFalse⟩
  · exact ⟨[true], by simp [fixedOutcomes, condA, evalPartial, Partial.isKnown,
      Partial.value!, Located.noLoc], hTrue⟩

private theorem child_certificate (st : SearchState)
    (hFalse : st.seen.contains [false] = true)
    (hTrue : st.seen.contains [true] = true) :
    ∀ r ∈ [Region.bool false, Region.bool true],
      ∃ v, fixedOutcomes [condA] [("a", r), ("b", .bool true)] = some v ∧
        st.seen.contains
          (List.map (eval vars (fillFirst [] [("a", r), ("b", .bool true)])) [condA]) = true := by
  intro r hr
  obtain ⟨v, hv, hs⟩ := child_fixed_seen st hFalse hTrue r hr
  have heval : eval vars (fillFirst [] [("a", r), ("b", .bool true)]) condA =
      (if (r == .bool true) = true then true else false) := by
    have hr' : r = .bool false ∨ r = .bool true := by simpa using hr
    rcases hr' with (rfl | rfl) <;>
      simp [vars, condA, eval, fillFirst, Located.noLoc]
  have hmap : List.map (eval vars (fillFirst [] [("a", r), ("b", .bool true)])) [condA] =
      [if (r == .bool true) = true then true else false] := by simp [heval]
  have hseen : st.seen.contains
      (List.map (eval vars (fillFirst [] [("a", r), ("b", .bool true)])) [condA]) = true := by
    rw [hmap]
    exact hs
  exact ⟨v, hv, hseen⟩

-- These examples quantify over any state satisfying the checked concrete premises.
example (st : SearchState) (hLeaves : st.leaves = 2)
    (hFalse : st.seen.contains [false] = true)
    (hTrue : st.seen.contains [true] = true) :
    visit.visitRegions vars [condA] 10 4 "a" []
      [Region.bool false, Region.bool true] [("b", .bool true)] st =
      .ok { st with leaves := 4 } := by
  have hchild := child_certificate st hFalse hTrue
  rw [visitRegions_fixed_seen_nonempty vars [condA] 10 4 "a" []
    [Region.bool false, Region.bool true] [("b", .bool true)] st hchild (by decide)]
  simp [hLeaves]

example (st : SearchState) (hLeaves : st.leaves = 2)
    (hFalse : st.seen.contains [false] = true)
    (hTrue : st.seen.contains [true] = true) :
    visit.visitRegions vars [condA] 10 3 "a" []
      [Region.bool false, Region.bool true] [("b", .bool true)] st =
      .error (.budget 4) := by
  have hchild := child_certificate st hFalse hTrue
  rw [visitRegions_fixed_seen_nonempty vars [condA] 10 3 "a" []
    [Region.bool false, Region.bool true] [("b", .bool true)] st hchild (by decide)]
  simp [hLeaves]

end Silmaril.Wasm.Wax.Full.Conditions.ReachableSiblingAccountingTests
