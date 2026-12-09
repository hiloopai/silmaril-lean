module

public import Silmaril.Languages.Starlark.Functions.CallDepth.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.CallDepth

open Silmaril.Languages.Starlark.Functions.CallDepth

theorem active_iff_any (stack : Stack) (code : Code) :
    Active stack code ↔ stack.any (hasCode code) = true := by
  unfold Active
  rw [Array.any_eq_true']
  constructor
  · rintro ⟨policy, mem⟩
    exact ⟨.user code policy, mem, by simp [hasCode]⟩
  · rintro ⟨frame, mem, eq⟩
    cases frame with
    | builtin => simp [hasCode] at eq
    | user other policy =>
      have same : other = code := by simpa [hasCode] using eq
      subst other
      exact ⟨policy, mem⟩

theorem enters_iff (stack : Stack) (frame : Frame) (out : EStateM.Result Fault Stack Unit) :
    Enters stack frame out ↔ enter frame stack = out := by
  constructor
  · intro h
    cases h with
    | builtin => rfl
    | recursive within => simp [enter, show ¬ maxDepth < stack.size + 1 by omega]
    | overflow above => simp [enter, above]
    | nonrecursive absent => simp [enter, mt (active_iff_any _ _).mpr absent]
    | reentry present => simp [enter, (active_iff_any _ _).mp present]
  · rintro rfl
    cases frame with
    | builtin => exact .builtin
    | user code policy =>
      cases policy with
      | false =>
        by_cases present : Active stack code
        · simpa [enter, (active_iff_any _ _).mp present] using Enters.reentry present
        · simpa [enter, mt (active_iff_any _ _).mpr present] using Enters.nonrecursive present
      | true =>
        by_cases above : maxDepth < stack.size + 1
        · simpa [enter, above] using Enters.overflow above
        · simpa [enter, above] using Enters.recursive (Nat.le_of_not_gt above)

end Silmaril.Proofs.Languages.Starlark.Functions.CallDepth
