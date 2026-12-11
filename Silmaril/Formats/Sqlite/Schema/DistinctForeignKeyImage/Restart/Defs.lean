module

public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Defs

/-! Admission to a new tracked run. Full rollback and BEGIN themselves
are the existing connection operations. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart

open Silmaril.Relational.ForeignKey (total)
open Silmaril.SQLite.Relational.ForeignKey IntegerWrites

def closed (origin : Distinct.Store) : Connection Distinct.Store :=
  { enabled := true, current := { db := origin } }

def fresh (origin : Distinct.Store) : Connection Distinct.Store :=
  { closed origin with tx := some { origin, outerName := none } }

/-- Client admission after closure. Check all three counters independently
and recount both named edges. A refusal here is not a SQLite BEGIN error. -/
def begin? (a : Profile) (s : Connection Distinct.Store) : Option (Connection Distinct.Store) :=
  if s.enabled = true ∧ s.force = false ∧ s.current.counters = {} ∧
      total (Distinct.engine a.timing).edges s.current.db = 0 then s.beginTx
  else none

end Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart
