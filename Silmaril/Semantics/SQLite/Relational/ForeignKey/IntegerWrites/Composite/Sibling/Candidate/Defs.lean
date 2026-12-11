module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Defs

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

/-- Construct a patch for the closed, enabled DELETE CASCADE pair.
Check depth before looking for the parent. Both actions match the old
parent rows in `d`, and the second edits only the first pass's survivors. -/
def candidate (d : Store) (id : Int64) (first : Bool) (depth : Nat) : Except Refusal (Patch d) :=
  if 1 ≤ depth then
    let root := Patch.ofParent d (TableEdit.eraseWhere d.p (target id))
    let one := TableEdit.eraseWhere root.after.c (hit d id first)
    let two := TableEdit.eraseWhere one.after (hit d id (!first))
    .ok (root.seq (Patch.ofChild root.after (one.seq two)))
  else .error .depthLimit

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling
