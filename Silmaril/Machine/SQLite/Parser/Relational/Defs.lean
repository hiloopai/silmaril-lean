module

public import Silmaril.Machine.SQLite.Parser.Defs
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Defs

/-!
# Relational adapter for the point-read SQL parser

The concrete point-read parser keeps the syntax profile small: it recognizes
only `SELECT column FROM table WHERE rowid = ?1` with an optional semicolon.
This module separates that concrete recognition record from the semantic
representation already used by the SQLite relational executor.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Parser

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.CatalogExecutor (Names)

/-- The semantic name payload selected by the concrete point-read grammar. -/
def Statement.names (stmt : Statement) : Names :=
  ⟨stmt.table, stmt.column⟩

/-- Embed the concrete point-read parser result into the shared relational
statement representation. No binding is attached at parse time. -/
def Statement.toRelational (stmt : Statement) : Silmaril.SQLite.Relational.Statement Names :=
  ⟨stmt.names⟩

/-- Try to view a shared relational point-read statement as a concrete parser
statement. This adapter deliberately keeps the parser's normalized-name profile:
keywords and non-canonical names are rejected here instead of broadening the
concrete SQL grammar. -/
def Statement.ofRelational (stmt : Silmaril.SQLite.Relational.Statement Names) : Option Statement :=
  let parsed : Statement := ⟨stmt.source.table, stmt.source.column⟩
  if parsed.WellFormed then some parsed else none

/-- Attach an optional host-parameter binding to a parsed point read using the
shared relational invocation AST. -/
def Statement.invocation (stmt : Statement) (binding : Option (Int32 × Int64) := none) :
    Invocation Names :=
  ⟨stmt.toRelational, binding⟩

end Silmaril.Machine.SQLite.Parser
