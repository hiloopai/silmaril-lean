module

import Silmaril.Logic.Lem.Directives.Family.Priority.Tests
meta import Silmaril.Logic.Lem.Directives.Family.Priority.Tests
import Silmaril.Logic.Lem.Directives.Family.Indexed.Tests
meta import Silmaril.Logic.Lem.Directives.Family.Indexed.Tests
public import Lean.Data.Json

open Silmaril.Logic.Lem.Directives.Family in
public def main : IO Unit :=
  IO.println (Lean.toJson (Priority.Tests.oracleInputs ++ Indexed.Tests.oracleInputs)).compress
