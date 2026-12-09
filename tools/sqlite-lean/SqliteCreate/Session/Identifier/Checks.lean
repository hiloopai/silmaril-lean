module

public meta import SqliteCreate.Session.Identifier

namespace SqliteSession.Identifier.Checks

meta section

open Std.Internal.Parsec Std.Internal.Parsec.String

private def parseAll (p : Parser String) (input : String) : Option String :=
  match (p <* eof).run input with
  | .ok value => some value
  | .error _ => none

#guard parseAll Identifier.ordinary "selectx" = some "selectx"
#guard parseAll Identifier.ordinary "isnullx" = some "isnullx"
#guard parseAll Identifier.ordinary "select" = none
#guard parseAll Identifier.ordinary "SeLeCt" = none
#guard parseAll Identifier.ordinary "is" = none
#guard parseAll Identifier.ordinary "isnull" = none
#guard parseAll Identifier.ordinary "\"select\"" = some "select"
#guard parseAll Identifier.ordinary "\"\"" = none

#guard parseAll Identifier.savepoint "abort" = some "abort"
#guard parseAll Identifier.savepoint "is" = none
#guard parseAll Identifier.savepoint "isnull" = none
#guard parseAll Identifier.savepoint "selectx" = some "selectx"
#guard parseAll Identifier.savepoint "'select'" = some "select"
#guard parseAll Identifier.savepoint "[]" = some ""
#guard parseAll Identifier.savepoint "[a]]b]" = none

#guard parseAll Identifier.schema "select" = some "select"
#guard parseAll Identifier.schema "constraint" = none
#guard parseAll Identifier.schema "FoReIgN" = none
#guard parseAll Identifier.schema "`select`" = some "select"
#guard parseAll Identifier.schema "[]" = none

end

end SqliteSession.Identifier.Checks
