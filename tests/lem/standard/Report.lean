module

public import Lean.Data.Json
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Shared observations for complete Lem file links -/

public section
namespace Silmaril.Logic.Lem.Tests.Report
open Elaboration
open Lean (Json toJson)

def failure (phase : String) (e : Surface.Diagnostic) : Json :=
  Json.mkObj [("phase", toJson phase), ("file", toJson e.span.start.file),
    ("line", toJson e.span.start.line), ("column", toJson e.span.start.column),
    ("message", toJson e.message)]

def values {w : World} (claims : List (Claim w)) : List (Key × Bool) :=
  claims.map fun c => (c.key, c.run)

private def groupArrow {n} (ty : Core.Ty n) (text : String) : String :=
  if ty matches .arr .. then "(" ++ text ++ ")" else text

-- Render the closed scalar types and the rank-one comparison signatures
-- in the reference printer's notation. Preserve other nominal profiles verbatim.
def typeText (params : List String) : Core.Ty params.length → String
  | .param i => "'" ++ params[i.val]
  | .bool => "bool"
  | .nat => "nat"
  | t@(.named c _ _) =>
    if c.arity == 0 && c.numArity == 0 then String.intercalate "." (c.modulePath ++ [c.name])
    else reprStr t
  | .list t =>
    let elem := typeText params t
    "list " ++ (if t matches .arr .. | .list .. then "(" ++ elem ++ ")" else elem)
  | .prod a b => "(" ++ groupArrow a (typeText params a) ++ " * " ++ groupArrow b (typeText params b) ++ ")"
  | .arr a b => groupArrow a (typeText params a) ++ " -> " ++ typeText params b

private def typeOnly (site : String × Option String × Signature) : Json :=
  let (name, ascii, sig) := site
  Json.mkObj [("name", toJson name), ("ascii", toJson ascii), ("params", toJson sig.params),
    ("type", toJson (typeText sig.params sig.result))]

-- An installation records what actually reached the linked world. The
-- target-specific inventory below lists candidates even on blocked files.
private def installation : Job → Option Json
  | .install s d p => some (Json.mkObj [
      ("file", toJson d.span.start.file), ("line", toJson d.span.start.line),
      ("foreign", toJson (Lem.Standard.foreignSite (.install s d p))),
      ("scope", toJson s.path), ("values", toJson p.values),
      ("types", toJson (p.types.map (·.name))), ("metadata", toJson p.metadata),
      ("subjects", toJson p.subjects), ("aliases", toJson p.aliases), ("pendingAliases", toJson p.pendingAliases),
      ("unavailable", toJson (p.unavailable.map typeOnly)), ("awaitUndefined", toJson p.awaitUndefined),
      ("confirmsUndefined", toJson p.confirmsUndefined), ("unavailableAliases", toJson p.unavailableAliases),
      ("constructors", toJson p.constructors), ("reservedTypes", toJson p.typeReservations),
      ("pending", toJson (p.pending.map Prod.fst)), ("families", toJson p.families),
      ("typeBindings", toJson (p.typeBindings.map Prod.fst)), ("pendingFamily", toJson (p.pendingFamily.map Prod.fst))])
  | _ => none

private def jobFile : Job → String
  | .install _ d _ => d.span.start.file
  | .definition _ _ _ e | .claim _ _ _ e => e.span.start.file

private def definition : Job → Option Key
  | .definition k .. => some k
  | _ => none

def kind : Surface.ClaimKind → String
  | .assertion => "assert" | .theorem => "theorem" | .lemma => "lemma"

-- The runtime observes concrete claims only. Do not sample an open
-- theorem at the default point and count it as a Boolean assertion.
private def openClaim {w} (o : Obligation w) : Option Json :=
  match o.body with
  | .concrete _ => none
  | .schema ls ds .. =>
    let types := List.ofFn fun i => typeText ds.params (ds.ctx i)
    some <| Json.mkObj [("key", toJson o.key), ("kind", toJson (kind o.kind)),
      ("file", toJson o.source.span.start.file), ("line", toJson o.source.span.start.line),
      ("params", toJson ds.params), ("binders", toJson (ls.zip types))]

private def closedClaim {w} (c : Claim w) : Json :=
  Json.mkObj [("key", toJson c.key), ("kind", toJson (kind c.kind)),
    ("file", toJson c.source.span.start.file), ("line", toJson c.source.span.start.line)]

def outcome {t reg w inputs} (root : String) (r : Check (Build t reg w inputs))
    (observe := true) : Json :=
  match r with
  | .error e => failure "link" e
  | .ok b => Json.mkObj [("phase", toJson "ok"), ("order", toJson (b.order.map (·.filename))),
      ("rootJobs", toJson (b.files.jobs.countP fun j => jobFile j == root)),
      ("definitions", toJson (b.files.jobs.filterMap definition)),
      ("separated", toJson b.separated), ("jobs", toJson b.files.jobs.length),
      if observe then ("claims", toJson (values b.claims))
        else ("closedClaims", toJson (b.claims.map closedClaim)),
      ("openClaims", toJson (b.obligations.filterMap openClaim)),
      ("installations", toJson (b.files.jobs.filterMap installation))]

end Silmaril.Logic.Lem.Tests.Report
