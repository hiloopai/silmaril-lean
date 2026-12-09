module

public import Silmaril.Formats.Json.Profiles.Defs

/-! # Validating multipart JSON data

A plan retains the ordered JSON root and the values of the requested paths, in request order.
All objects must have distinct decoded UTF-16 keys, even outside the requested subtrees.
-/

@[expose] public section
namespace Silmaril.Formats.MultipartData

abbrev Path := KeyedJsonPath Json.Units
abbrev Value := Json.Ast Json.Decimal

structure Part where
  path : Path
  value : Value

structure Plan where
  root : Value
  parts : List Part

inductive ValidationError where
  | duplicateKeys
  | missingPath (path : Path)
  deriving Repr

/-- Resolve zero-based array indices and exact object keys against a unique-key document.
An empty path selects the root. -/
def validate (root : Value) (paths : List Path) : Except ValidationError Plan := do
  unless Json.distinctKeys root do throw .duplicateKeys
  let parts ← paths.mapM fun path => do
    let some value := root.get? path | throw (.missingPath path)
    pure { path, value : Part }
  return Plan.mk root parts

end Silmaril.Formats.MultipartData
