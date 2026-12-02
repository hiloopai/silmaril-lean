module

public import Silmaril.Formats.Dasl.Json.Source.Thms
public import Silmaril.Formats.Dasl.Json.Certificate.Elab
public meta import Lean.Elab.Command
public meta import Silmaril.Formats.Dasl.Json.Elab.Emit
public meta import Silmaril.Prelude.Bytes.Elab.Defs

namespace Silmaril.Formats.Dasl.Json.Elab

open Lean Elab Command Term

declare_syntax_cat daslJsonRequest
syntax ident " = " daslJsonPath : daslJsonRequest

declare_syntax_cat daslJsonInput
syntax "from_file " str : daslJsonInput
syntax "from_text " str : daslJsonInput

/-- Import a JSON document or, with `as_ndjson`, an NDJSON stream.
Paths consist of string keys and zero-based numeric array indices. -/
syntax (name := daslJsonFile) "dasl_json " ident daslJsonInput (&" as_ndjson")?
  (&" paths " "[" daslJsonRequest,* "]")? : command

elab_rules : command
  | `(dasl_json $id:ident $source:daslJsonInput $[as_ndjson%$ndjson]? $[paths [$requests,*]]?) => do
    let root := (← getCurrNamespace) ++ id.getId
    let input ← match source with
      | `(daslJsonInput| from_file $path:str) => liftCoreM do
        profileitM Exception "DASL read input" (← getOptions) (KBytes.Elab.readRelative path.getString)
      | `(daslJsonInput| from_text $text:str) => pure text.getString.toUTF8
      | _ => throwUnsupportedSyntax
    let mode := if ndjson.isSome then Source.Mode.ndjson else .json
    let saved ← get
    try
      liftTermElabM do
        let mut seenNames : Std.HashSet Name := {}
        let mut seenPaths : Std.HashSet Expr := {}
        let mut parsed := #[]
        for request in (requests.map (·.getElems)).getD #[] do
          let `(daslJsonRequest| $name:ident = $steps:daslJsonPath) := request | throwUnsupportedSyntax
          let path ← readPath steps
          if seenNames.contains name.getId then throwErrorAt name "duplicate JSON certificate name"
          let expr := pathExpr path
          if seenPaths.contains expr then throwErrorAt steps "duplicate JSON certificate path"
          seenNames := seenNames.insert name.getId
          seenPaths := seenPaths.insert expr
          parsed := parsed.push { name := name.getId, path }
        let published ← emitImport root input mode parsed
        for entry in published do
          registerPath root entry.request.path entry.rhs entry.theoremName
    catch ex =>
      set saved
      throw ex

end Silmaril.Formats.Dasl.Json.Elab
