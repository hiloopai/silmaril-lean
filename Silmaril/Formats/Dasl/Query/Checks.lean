module

import Silmaril.Formats.Dasl.Query.Json
import Silmaril.Formats.Dasl.Json.Elab.Fixture

namespace Silmaril.Formats.Dasl.Query

open Silmaril.Formats

inductive AbstractObject where
  | root
  | metadata
  | leaf
  deriving DecidableEq

def abstractStep : AbstractObject → Step → Option AbstractObject
  | .root, .field "meta" => some .metadata
  | .metadata, .field "items" => some .leaf
  | _, _ => none

instance : Accessor AbstractObject := ⟨abstractStep⟩

private def abstractRoot : AbstractObject := .root

@[dasl_query] theorem abstract_accessor_root :
    Accessor.step abstractRoot (.field "meta") = some AbstractObject.metadata := rfl

@[dasl_query] theorem abstract_accessor_meta :
    Accessor.step AbstractObject.metadata (.field "items") = some AbstractObject.leaf := rfl

example : follow abstractRoot [.field "meta", .field "items"] = some AbstractObject.leaf := by
  simp only [dasl_query]

private def object : Value :=
  .dict {"users"} (fun _ => .list 1 (fun _ => .dict {"name"} (fun _ => .string "Ada")))

@[dasl_query] theorem object_users :
    field? object "users" = some (.list 1 (fun _ => .dict {"name"} (fun _ => .string "Ada"))) := by
  simp [field?, object]

@[dasl_query] theorem object_missing : field? object "missing" = none := by
  simp [field?, object]

example : field? object "users" = some (.list 1 (fun _ => .dict {"name"} (fun _ => .string "Ada"))) := by
  simp only [dasl_query]

example : field? object "missing" = none := by
  simp only [dasl_query]

example : (QueryOps.each).run (.list 1 (fun _ => .string "Ada")) = some [.string "Ada"] := by
  simp [QueryOps.each, children]

open Silmaril.Formats.Dasl.Query.Json

private def ast : Silmaril.Formats.Dasl.Query.Json.Ast :=
  .map (.objCons (Silmaril.Formats.JsonWire.stringUnits "items")
    (.list (.cons (.scalar (some (.number ⟨false, 2, 0⟩)))
      (.cons (.scalar (some (.number ⟨false, 3, 0⟩))) .nil)))
    (.objCons (Silmaril.Formats.JsonWire.stringUnits "label"
      ) (.scalar (some (.string (Silmaril.Formats.JsonWire.stringUnits "ok")))) .objNil))

private def json : Bytes := normalize ast

example : Normalized json ast := by
  simpa only [json] using normalize_is_normalized ast

example : Parsed json ast := by
  simpa only [json] using parse_normalized ast

example : ByteEquivalent json (normalize ast) := rfl

example : SourceDaslEquivalent json (toDasl ast) := by
  apply sourceDaslEquivalent_of_ast
  exact parse_normalized ast

example : SourceDocumentEquivalent Silmaril.Formats.Dasl.Json.Checks.Example.source
    .json Silmaril.Formats.Dasl.Json.Checks.Example :=
  sourceDocumentEquivalent_of_document Silmaril.Formats.Dasl.Json.Checks.Example.parsed

example : AstEquivalent ast ast := by
  apply astEquivalent_of_byteEquivalent (leftParsed := parse_normalized ast)
    (rightParsed := parse_normalized ast)
  rfl

example : AstEquivalent ast ast := by
  apply astEquivalent_of_daslEquivalent
  exact dasl_equivalent_of_astEquivalent rfl

end Silmaril.Formats.Dasl.Query
