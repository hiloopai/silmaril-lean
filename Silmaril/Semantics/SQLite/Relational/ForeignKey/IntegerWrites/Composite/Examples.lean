module

import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Generate

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite

private def start : Connection Store := { enabled := true, current := { db := empty } }

private def cfg : Config := { active := { onUpdate := .cascade }, passive := { deferred := true } }

private def transfer (force : Bool) : Option (Int × Int × Bool) := do
  let tx ← start.beginTx
  let s ← ((engine cfg).writeAll (tx.deferForeignKeys force)
    [.insertParent 1 (some 1, some 2), .insertChild 1 (some 2, some 1)]).toOption
  let op := Op.changeChild 1 (some (some 1, some 2))
  let x ← (generate cfg s.enabled s.force s.current.db op).toOption
  return (delta true x, delta false x, ((engine cfg).write s op).isOk)

#guard transfer false == some (1, -1, false)
#guard transfer true == some (1, -1, true)

private def competing : Config := { cfg with passive := { onUpdate := .setNull } }

example (s : Connection Store) (op : Op) : (engine competing).write s op = .error .unsupported :=
  unsupported competing s op (.inr (by decide))

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite
