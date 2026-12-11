module

import Silmaril.Logic.Lem.Pattern.Partial.PPC
meta import Silmaril.Logic.Lem.Pattern.Partial.PPC
import Silmaril.Logic.Lem.Pattern.Partial.Exps
meta import Silmaril.Logic.Lem.Pattern.Partial.Exps
import Lean.Data.Json

/-! # Compare the input strings certified by the pattern proofs with the pin -/

open Silmaril.Logic.Lem Pattern.Partial

private def sources {ss} (_ : Shallow.Parsed ss) := ss

public def main (args : List String) : IO Unit := do
  let inputs := if args == ["exps"] then [sources Exps.files, sources Exps.pairFiles]
    else [sources OptionMap.files, sources MachineValue.files]
  IO.println (Lean.toJson inputs).compress
