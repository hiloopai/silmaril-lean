module

public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Defs

/-! Projections of the closed two-parent profile. Admission remains with
the existing image inspector and whole-catalog recognizer. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage

open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Silmaril.Relational.ForeignKey (Edge)

/-- Follow the child catalog's key order. Match the owner and both ordered
column lists, retaining the entire timed declaration at each match. -/
def Profile.catalogOrder (a : Profile) : BoundWrites.Declarations :=
  Distinct.child.foreignKeys.flatMap fun k => a.declarations.filter fun (owner, d) =>
    owner == "c" && d.child.columns == k.child.columns && d.parentTable == k.parentTable &&
      d.parentColumns.map (·.columns) == some k.parentColumns.columns

/-- Resolve the actual declaration and select the parent population by name. -/
def Profile.declaredEdges? (a : Profile) : Option (List (Edge Distinct.Store)) :=
  a.catalogOrder.mapM fun (_, d) =>
    (Distinct.Name.parse d.parentTable).bind fun n =>
      (resolve d parent []).map fun pairs =>
        edge (child := Distinct.child) (parent := parent) model sem d pairs
          (fun db => db.c.rows) (fun db => (db.atParent n).rows)

end Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage
