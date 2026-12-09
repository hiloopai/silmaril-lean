module

public import Silmaril.Formats.Parquet.Footer.Validation.Defs

/-! A kernel-reducible reference for `Footer.schemaLeavesWith`.

The footer check keeps each group's sibling names in a `Std.HashSet String`.
The kernel cannot reduce `String.hash`, so `decide +kernel` cannot run that
check on concrete bytes. This reference keeps the names in a list. `Thms.lean`
proves it equal to `schemaLeavesWith` for every input. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Footer.ListNames

/-- A schema group with its sibling-name set as a list. -/
structure ListGroup where
  pathRev : List (Nat × String)
  remaining : Nat
  names : List String

def listGo {α : Type} (project : List (Nat × String) → PhysicalType → α) (maxDepth : Nat)
    (nodes : List SchemaElement) (ordinal : Nat) (groups : List ListGroup)
    (leaves : List α) : Except ValidationError (List α) := do
  let groups := groups.dropWhile (·.remaining == 0)
  match nodes, groups with
  | [], [] => pure leaves.reverse
  | node :: nodes, parent :: ancestors =>
    if parent.names.contains node.name || node.repetition.isNone then throw .schema
    if maxDepth ≤ groups.length then throw .schemaDepth
    let path := (ordinal, node.name) :: parent.pathRev
    let parent := { parent with remaining := parent.remaining - 1, names := node.name :: parent.names }
    let groups := parent :: ancestors
    match node.physicalType with
    | some type =>
      if node.numChildren.getD 0 ≠ 0 || (type == .fixedLenByteArray && node.typeLength.getD 0 ≤ 0) then
        throw .schema
      listGo project maxDepth nodes (ordinal + 1) groups (project path.reverse type :: leaves)
    | none =>
      let count := node.numChildren.getD 0
      if count ≤ 0 || node.typeLength.isSome then throw .schema
      listGo project maxDepth nodes (ordinal + 1) (⟨path, count.toNat, []⟩ :: groups) leaves
  | _, _ => throw .schema

def schemaLeavesWithList {α : Type} (project : List (Nat × String) → PhysicalType → α)
    (maxDepth : Nat) (schema : List SchemaElement) : Except ValidationError (List α) := do
  let root :: nodes := schema | throw .schema
  let some count := root.numChildren | throw .schema
  if root.physicalType.isSome || root.typeLength.isSome || count ≤ 0 ||
      (root.repetition.isSome && root.repetition != some .required) then throw .schema
  if maxDepth = 0 then throw .schemaDepth
  listGo project maxDepth nodes 1 [⟨[], count.toNat, []⟩] []

end Silmaril.Formats.Parquet.Footer.ListNames
