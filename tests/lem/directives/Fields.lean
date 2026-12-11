module

import Silmaril.Logic.Lem.Directives.Linker.Field.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Tests
import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Tests
import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Mixed
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Mixed
public import Lean.Data.Json

open Silmaril.Logic.Lem.Directives.Linker.Field in
public def main : IO Unit :=
  IO.println (Lean.toJson (Tests.oracleInputs ++ [Whole.Tests.oracleInputs, Whole.Mixed.oracleInputs])).compress
