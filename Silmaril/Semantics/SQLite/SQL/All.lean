module

public import Silmaril.Semantics.SQLite.SQL.Name.Thms
public import Silmaril.Semantics.SQLite.SQL.Symbol.Thms
public import Silmaril.Semantics.SQLite.SQL.Scope.Thms
public import Silmaril.Semantics.SQLite.SQL.Checks
public import Silmaril.Semantics.SQLite.SQL.Coverage

/-! Public entry point for SQLite SQL AST: scoped syntax, qualified name types,
symbol types (functions, aggregates, collations) with built-in/user-defined
separation, embedding/projection with laws, and checked examples at every
scope level. -/
