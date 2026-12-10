module

import Lean.Data.Json
import Silmaril.Logic.Lem.Library.Structural.Maybe.Tags.Thms
import Silmaril.Logic.Lem.Library.Structural.Combinators
import Silmaril.Logic.Lem.Library.Structural.Tuple
import Silmaril.Logic.Lem.Library.Structural.Maybe.Operations.Thms
import Silmaril.Logic.Lem.Library.Structural.Maybe.Selector
import Silmaril.Logic.Lem.Library.Structural.Equality.Thms
import Silmaril.Logic.Lem.Library.Structural.FunctionExtra
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! Replay original import batches or isolated cases through the standard policy. -/

open Silmaril.Logic.Lem
open Lean (Json toJson)

-- Read the strings indexed by the actual parse certificates, including escapes.
private def original {ss : Elaboration.Sources} (_ : Shallow.Parsed ss) := ss

open Library.Structural in
private def literals := [
  original Combinators.identityFiles, original Combinators.constFiles,
  original Combinators.combFiles, original Combinators.applyFiles,
  original Combinators.revApplyFiles, original Combinators.flipFiles,
  original Tuple.functionCurryFiles, original Tuple.functionUncurryFiles,
  original Tuple.fstFiles, original Tuple.sndFiles, original Tuple.curryFiles,
  original Tuple.uncurryFiles, original Tuple.swapFiles, original Tuple.isaSwapFiles,
  original Maybe.Source.Tags.files,
  original Maybe.Source.files, original Either.Source.files,
  original Maybe.Source.equalFiles, original Either.Source.equalFiles,
  original Maybe.Source.monadFiles,
  original Maybe.Source.Selector.inputs, original Description.Source.inputs]

private def replay (t : Surface.Target) (sources : Elaboration.Sources) (checkClaims : Bool) : Json :=
  match Standard.linkSources t sources with
  | .error e => Json.mkObj [
      ("error", toJson e.message), ("file", toJson e.span.start.file), ("line", toJson e.span.start.line)]
  | .ok linked =>
    let b := linked.development
    let cs := if checkClaims then b.claims.map fun c => (c.key, c.run) else []
    Json.mkObj [("order", toJson b.order.length), ("claims", toJson cs),
      ("sites", toJson linked.foreignSites.length)]

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected JSON batches")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let inputs : List (String × Bool × Elaboration.Sources) ← IO.ofExcept (Lean.fromJson? json)
  IO.println (toJson literals).compress
  for (name, checkClaims, sources) in inputs do
    IO.println (Json.mkObj [("name", toJson name), ("hol", replay .hol sources checkClaims),
      ("isabelle", replay .isabelle sources checkClaims)]).compress
