module

import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples
import Lean.Data.Json

/-! Input bytes shared with the kernel regressions. -/

open Silmaril.Logic.Lem.Recursion.Spine.Mutual.Examples

public def main : IO Unit :=
  IO.println (Lean.toJson (texts peers ++ texts fold ++ texts plain)).compress
