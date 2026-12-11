module

public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Defs

/-! Exact comparison of complete records from two already bound traversals. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.ClusteredSecondary

open BTree.Wire.Tree (Entry Limits)
variable {file : Bytes} {limits : Limits} {s : Integrity.WholeImage.Snapshot file limits}

def decodeTuple? (entry : Entry) : Option (List Value) := do
  let .indexRecord raw := entry | none
  return (← Record.decode? .utf8 (Bytes.ofList raw)).toList

namespace Binding

variable (b : Binding s)

/-- Retain every storage class. Only decoding and width gate the secondary projection. -/
def tuple? (entry : Entry) : Option (List Value) := do
  let xs ← decodeTuple? entry
  guard (xs.length = b.plan.fields.length)
  return xs

def tuples? : Option (List (List Value)) :=
  b.secondary.tree.assembly.entries.mapM b.tuple?

/-- None stops comparison. Some false means both streams projected and
their complete records differ as multisets. No order or uniqueness test. -/
def corresponds? : Option Bool := do
  let rows ← b.owner.rows?
  let actual ← b.tuples?
  return decide (actual.Perm (rows.map b.project))

end Binding
end Silmaril.Formats.Sqlite.Schema.ClusteredSecondary
