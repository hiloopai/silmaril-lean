module
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Correspondence.Defs
import Silmaril.Proofs.Formats.Sqlite.Sql.Transactions.Lemon.Correspondence

namespace Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Certificate

open Silmaril.Formats.Lemon.Table.Runtime (PushQueries)

/-- The finite check implies exact recognition for arbitrarily long token
lists. Each push can use any fuel budget at least `fuelBound`. -/
public theorem run_eq {table : PushQueries} {frontier : List Node}
    (checked : check table frontier = true) (more : Nat) (tokens : List Token) :
    run table (fuelBound + more) tokens = syntaxResult (recognize tokens) :=
  Proofs.Formats.Sqlite.Sql.Transactions.Lemon.run_eq checked more tokens

/-- Agreement on single pushes transports the finite check to another table. -/
public theorem check_of_sameFeeds {reference candidate : PushQueries} {frontier : List Node}
    (checked : check reference frontier = true) (same : sameFeeds reference candidate frontier = true) :
    check candidate frontier = true :=
  Proofs.Formats.Sqlite.Sql.Transactions.Lemon.check_of_sameFeeds checked same

end Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Certificate
