module
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Defs

/-! Reports over a checked UNIQUE binding with exactly one explicit companion.
The snapshot, predicates, report producer and budget algebra are shared. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired

open Silmaril.Formats.Sqlite.Schema.IndexMetadata (Observation)
open WholeImage (Snapshot)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}
  {o : Observation}

def explicit {d : Declaration} {x : Option (Slot s)} (c : Companion d x (some o)) :
    WholeImage.IndexOrder.Pair :=
  c.explicit?.get (by cases c; rfl)

variable (b : Binding s (some o))

def owner : WholeImage.TableOrder.Pair :=
  (tableDef b.decl.base, b.slots.owner.2.assembly)

/-- The owner's UNIQUE declaration creates the first link. The NULL record
binds its root without relinking. The explicit declaration prepends once. -/
def schedule : List WholeImage.IndexOrder.Pair :=
  WholeImage.IndexOrder.link (owner b).1.name [b.automatic] (explicit b.extra)

/-- Use the existing STRICT row checks only. SQL was checked by the binding.
In particular, do not interpret the constraint-free intermediate SQL. -/
def rowSchema : Report.Schema :=
  { schemaOf [.table b.decl.base] with interp := fun _ => none }

structure Checked where
  table : Report.TableData
  projected : WholeImage.projectTable (schedule b) (owner b) = .ok table
  trace : List Report.Issue
  produced : WholeImage.issues (rowSchema b) [table] = .ok trace
  quick : Report.project .quick trace = [] ↔ WholeImage.Quick (rowSchema b) [table]
  full : trace = [] ↔ WholeImage.Full (rowSchema b) [table]

/-- Check agreement of the complete trace with both existing predicates.
Negative verdicts remain completed reports. Preserve projection and producer stops. -/
def inspect : Except WholeImage.Stop (Checked b) :=
  match hp : WholeImage.projectTable (schedule b) (owner b) with
  | .error why => .error why
  | .ok t => match hi : WholeImage.issues (rowSchema b) [t] with
    | .error why => .error why
    | .ok xs =>
      if h : (Report.project .quick xs = [] ↔ WholeImage.Quick (rowSchema b) [t]) ∧
          (xs = [] ↔ WholeImage.Full (rowSchema b) [t]) then
        .ok ⟨t, hp, xs, hi, h.1, h.2⟩
      else .error .disagreement

def run (p : Profile) (budget : Report.Budget := .limited Report.defaultLimit) :
    Except WholeImage.Stop Report.View :=
  (inspect b).map fun c => Report.observe p budget c.trace

end Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired
