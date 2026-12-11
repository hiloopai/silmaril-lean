module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Tests
meta import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Tests
import Lean.Data.Json

/-! Source bytes for the symbolic clause printer replay. -/

public def main : IO Unit :=
  IO.println (Lean.toJson Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Tests.fixtures).compress
