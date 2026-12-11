module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Tests
meta import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Tests
import Lean.Data.Json

/-! Source bytes for the mutual clause printer replay. -/

public def main : IO Unit :=
  IO.println (Lean.toJson Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Tests.fixtures).compress
