module

public import Silmaril.Machine.SQLite.Parser.Thms
public import Silmaril.Machine.SQLite.Parser.Relational.Defs

/-!
# Round-trip laws for the point-read parser's relational adapter
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Parser

open Silmaril.SQLite.Relational.CatalogExecutor (Names)

/-- Well-formed concrete parser statements round-trip through the shared
relational point-read statement representation. -/
theorem Statement.ofRelational_toRelational {stmt : Statement} (h : stmt.WellFormed) :
    Statement.ofRelational stmt.toRelational = some stmt := by
  simp [Statement.ofRelational, Statement.toRelational, Statement.names, h]

/-- Any successfully parsed token stream maps to a relational statement that can
be projected back to the same concrete parser statement. -/
theorem parse_toRelational_roundTrip {tokens : State} {stmt : Statement}
    (h : parse tokens = some stmt) :
    Statement.ofRelational stmt.toRelational = some stmt := by
  exact Statement.ofRelational_toRelational ((parse_iff tokens stmt).1 h).1

/-- Rendering a well-formed point read, parsing it, and adapting it to the
shared relational statement representation preserves the selected names. -/
theorem parse_printTokens_toRelational {stmt : Statement} (h : stmt.WellFormed) :
    (parse (printTokens stmt)).map Statement.toRelational = some stmt.toRelational := by
  simp [parse_printTokens h]

end Silmaril.Machine.SQLite.Parser
