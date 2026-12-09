module

public import Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Call.KeywordSpread

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread

/-- Successful merges keep original tags and order. -/
theorem merge_success (existing incoming reached : Keywords)
    (success : merge existing incoming = .ok reached) : reached = existing ++ incoming :=
  Proofs.Languages.Python.Core.Closure.Call.KeywordSpread.merge_success existing incoming reached success

/-- Collision stops without inspecting the remaining group. -/
theorem merge_duplicate (existing : Keywords) (entry : Core.Module.Dictionary.Atom × Value) (rest : Keywords)
    (duplicate : existing.any (fun retained => retained.1.equal entry.1) = true) :
    merge existing (entry :: rest) = .error entry.1 := by
  simp [merge, duplicate]

end Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread
