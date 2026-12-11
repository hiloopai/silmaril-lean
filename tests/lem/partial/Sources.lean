module

import Silmaril.Logic.Lem.Pattern.Partial.PPC
meta import Silmaril.Logic.Lem.Pattern.Partial.PPC
import Lean.Data.Json

/-! # Compare the input strings certified by the PPC proofs with the pin -/

open Silmaril.Logic.Lem Pattern.Partial

private def sources {ss} (_ : Shallow.Parsed ss) := ss

public def main : IO Unit := do
  IO.println (Lean.toJson [sources OptionMap.files, sources MachineValue.files]).compress
