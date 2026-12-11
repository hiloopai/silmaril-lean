module

import Silmaril.Logic.Lem.Directives.Linker.Field.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Tests
import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Tests
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Tests
import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Mixed
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Mixed
import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.SupplementTests
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.SupplementTests
public import Lean.Data.Json

open Silmaril.Logic.Lem.Directives.Linker.Field in
public def main : IO Unit :=
  let files := [Whole.Tests.oracleInputs, Whole.Mixed.oracleInputs, Whole.SupplementTests.oracleInputs]
  IO.println (Lean.toJson (Tests.oracleInputs ++ files)).compress
