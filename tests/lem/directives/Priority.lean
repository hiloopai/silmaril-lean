module

import Silmaril.Logic.Lem.Directives.Family.Priority.Tests
meta import Silmaril.Logic.Lem.Directives.Family.Priority.Tests
public import Lean.Data.Json

open Silmaril.Logic.Lem.Directives.Family.Priority in
public def main : IO Unit := IO.println (Lean.toJson Tests.oracleInputs).compress
