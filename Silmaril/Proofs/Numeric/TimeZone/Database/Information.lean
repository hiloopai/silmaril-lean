module

public import Silmaril.Numeric.TimeZone.Database.Defs

public section

namespace Silmaril.Proofs.Numeric.TimeZone.Database

open Silmaril.Numeric.TimeZone Silmaril.Numeric.TimeZone.Database

theorem union_isLeastUpperBound {left right : Database} (compatible : left.Compatible right) :
    left.IncludedIn (left.union right) ∧ right.IncludedIn (left.union right) ∧
      ∀ upper, left.IncludedIn upper → right.IncludedIn upper → (left.union right).IncludedIn upper := by
  refine ⟨?_, ?_, ?_⟩
  · intro key entry known
    simp [union, known]
  · intro key entry known
    cases leftRead : left.entry key with
    | none => simpa [union, leftRead] using known
    | some other => simp [union, leftRead, compatible leftRead known]
  · intro upper includesLeft includesRight key entry known
    cases leftRead : left.entry key with
    | none => exact includesRight (by simpa [union, leftRead] using known)
    | some other => exact includesLeft (by simpa [union, leftRead] using known)

end Silmaril.Proofs.Numeric.TimeZone.Database
