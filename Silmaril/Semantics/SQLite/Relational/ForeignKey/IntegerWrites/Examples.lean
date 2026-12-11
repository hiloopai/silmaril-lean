module

import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Autocommit.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Generate

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

-- These are profile refusals. SQLite may coerce inputs or allocate an id.
example : parentInput .null = .error .unsupported := rfl
example (t : Text) : childInput (.text t) = .error .unsupported := rfl

private def empty : Connection Store := { current := { db := .empty }, enabled := true }

-- Automatic parent id allocation is outside the generator's input profile.
example : (engine {}).write empty (.insertParent .null) = .error .unsupported :=
  (engine {}).write_generation_error empty (.insertParent .null) rfl

private def refused (op : Op) : Option Refusal :=
  match write {} empty op with
  | .ok _ => none
  | .error e => some e

#guard refused (.insertChild 1 (.text (.utf8 "7"))) == some .unsupported
#guard refused (.insertParent .null) == some .unsupported
#guard refused (.updateParent 7 (.blob ByteArray.empty)) == some .unsupported
#guard refused (.insertChild 1 (.integer 7)) == some .foreignKey
#guard refused (.insertChild 1 .null) == none

private def batch : Option Bool := do
  let cfg := { policy := { deferred := true, onUpdate := .cascade } : Config }
  let tx ← empty.beginTx
  let t ← (writeAll cfg tx [.insertChild 1 (.integer 7), .insertParent (.integer 7),
    .updateParent 7 (.integer 8)]).toOption
  let u ← t.commit
  return fk.holds u.current.db.snapshot.tables u.current.db.c &&
    u.current.db.c.columnValues 0 == [.integer 8]

#guard batch == some true

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
