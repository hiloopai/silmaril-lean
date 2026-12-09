module

public import Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread.Defs

@[expose] public section
namespace Silmaril.Proofs.Languages.Python.Core.Closure.Call.KeywordSpread

open Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread (Keywords merge)

/-- Successful merges keep both original sequences, including their tags. -/
theorem merge_success (existing incoming reached : Keywords)
    (success : merge existing incoming = .ok reached) : reached = existing ++ incoming := by
  induction incoming generalizing existing with
  | nil => simpa [merge, eq_comm] using success
  | cons entry rest ih =>
    by_cases duplicate : existing.any (fun retained => retained.1.equal entry.1) = true
    · simp [merge, duplicate] at success
    · rw [merge, ite_eq_right duplicate] at success
      simpa only [List.append_assoc, List.singleton_append] using ih _ success

end Silmaril.Proofs.Languages.Python.Core.Closure.Call.KeywordSpread
