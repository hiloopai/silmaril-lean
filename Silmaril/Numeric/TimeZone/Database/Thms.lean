module

public import Silmaril.Numeric.TimeZone.Database.Defs
import Silmaril.Proofs.Numeric.TimeZone.Database.Agreement
import Silmaril.Proofs.Numeric.TimeZone.Database.Information

public section

namespace Silmaril.Numeric.TimeZone.Database

/-- Each emitted read records the exact entry observed in the snapshot. -/
theorem query_matchesTrace {α : Type} (db : Database) (request : Query α) :
    db.MatchesTrace (db.query request).trace :=
  Proofs.Numeric.TimeZone.Database.query_matchesTrace db request

/-- For the same request, agreement with the observed reads determines both
    the result and the complete ordered trace. -/
theorem query_eq_of_matchesTrace {α : Type} {db other : Database} {request : Query α}
    (agreement : other.MatchesTrace (db.query request).trace) :
    other.query request = db.query request :=
  Proofs.Numeric.TimeZone.Database.query_eq_of_matchesTrace agreement

/-- Adding information preserves a query and its trace when every read was present. -/
theorem query_eq_of_includedIn {α : Type} {db other : Database} {request : Query α}
    (included : db.IncludedIn other)
    (present : ∀ read ∈ (db.query request).trace, read.entry.isSome = true) :
    other.query request = db.query request :=
  Proofs.Numeric.TimeZone.Database.query_eq_of_includedIn included present

/-- For compatible snapshots the union is their least upper bound. -/
theorem union_isLeastUpperBound {left right : Database} (compatible : left.Compatible right) :
    left.IncludedIn (left.union right) ∧ right.IncludedIn (left.union right) ∧
      ∀ upper, left.IncludedIn upper → right.IncludedIn upper → (left.union right).IncludedIn upper :=
  Proofs.Numeric.TimeZone.Database.union_isLeastUpperBound compatible

/-- Conflicting present entries prevent a common extension. -/
theorem compatible_of_common_upper {left right upper : Database}
    (includesLeft : left.IncludedIn upper) (includesRight : right.IncludedIn upper) :
    left.Compatible right := by
  intro key a b leftRead rightRead
  exact Option.some.inj ((includesLeft leftRead).symm.trans (includesRight rightRead))

end Silmaril.Numeric.TimeZone.Database
