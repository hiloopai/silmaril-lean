module

import Silmaril.Logic.Lem.Directives.Linker.Field.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Tests
public import Lean.Data.Json

public def main : IO Unit :=
  IO.println (Lean.toJson Silmaril.Logic.Lem.Directives.Linker.Field.Tests.oracleInputs).compress
