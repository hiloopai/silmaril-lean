module

import Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting
meta import Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccounting

namespace Silmaril.Wasm.Wax.Full.Conditions.SiblingAccountingTests

private def boolInfo : VarInfo := { kind := .bool }
private def x : String := "a"
private def rest : List (String × VarInfo) := []
private def rs : List Region := [.bool false, .bool true]
private def cond : Cond := .and []
private def seenBoth : Std.HashSet (List Bool) :=
  Std.HashSet.insert (Std.HashSet.insert {} [true]) [false]
private def st : SearchState := { seen := seenBoth, out := #[], leaves := 1 }

private theorem child_fixed_seen :
    ∀ r ∈ rs, ∃ v, fixedOutcomes [cond] [(x, r)] = some v ∧
      st.seen.contains ([true]) = true := by
  intro r hr
  exact ⟨[true], by rfl, by simp [st, seenBoth]⟩

-- Two fixed, already-seen siblings fit exactly and consume two leaves.
example :
    visit.visitRegions [(x, boolInfo)] [cond] 0 3 x rest rs [] st =
      .ok { st with leaves := 3 } := by
  apply visitRegions_fixed_seen_nonempty
  · intro r hr
    obtain ⟨v, hv, hs⟩ := child_fixed_seen r hr
    have heval : eval [(x, boolInfo)] (fillFirst rest [(x, r)]) cond = true := by
      simp [x, rest, cond, boolInfo, eval, evalAll, fillFirst]
    exact ⟨v, hv, by simpa [heval, st] using hs⟩
  · decide

-- The same sibling list reports the first budget overflow at budget + 1.
example :
    visit.visitRegions [(x, boolInfo)] [cond] 0 2 x rest rs [] st =
      .error (.budget 3) := by
  apply visitRegions_fixed_seen_nonempty
  · intro r hr
    obtain ⟨v, hv, hs⟩ := child_fixed_seen r hr
    have heval : eval [(x, boolInfo)] (fillFirst rest [(x, r)]) cond = true := by
      simp [x, rest, cond, boolInfo, eval, evalAll, fillFirst]
    exact ⟨v, hv, by simpa [heval, st] using hs⟩
  · decide

-- If the incoming state is already over budget, the first child reports leaves + 1.
example :
    visit.visitRegions [(x, boolInfo)] [cond] 0 0 x rest rs [] st =
      .error (.budget 2) := by
  apply visitRegions_fixed_seen_nonempty
  · intro r hr
    obtain ⟨v, hv, hs⟩ := child_fixed_seen r hr
    have heval : eval [(x, boolInfo)] (fillFirst rest [(x, r)]) cond = true := by
      simp [x, rest, cond, boolInfo, eval, evalAll, fillFirst]
    exact ⟨v, hv, by simpa [heval, st] using hs⟩
  · decide

end Silmaril.Wasm.Wax.Full.Conditions.SiblingAccountingTests
