module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Autocommit.Gate

/-! Implicit transaction completion for one generated write on a clean connection. -/

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Engine

open Silmaril.Relational.ForeignKey (Valid)

variable {DB Op : Type} (e : Engine DB Op) (s : Connection DB) (op : Op)

/-- A generator refusal propagates unchanged before either FK gate. -/
theorem write_generation_error {err : Refusal}
    (refused : e.generate s.enabled s.force s.current.db op = .error err) :
    e.write s op = .error err := by
  simp [write, refused, bind, Except.bind]

/-- A generated autocommit write passes both gates iff every edge holds.
The only accepted successor is the finished connection at that candidate. -/
theorem write_autocommit_iff (t : Connection DB) (x : e.Candidate s.current.db)
    (on : s.enabled = true) (mode : s.force = false) (auto : s.tx = none)
    (zero : s.current.counters = {}) (clean : Valid e.edges s.current.db)
    (generated : e.generate true false s.current.db op = .ok x) :
    e.write s op = .ok t ↔ Valid e.edges (e.after x) ∧ t = s.finish (e.after x) :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Autocommit.write_autocommit_iff
    e s t op x on mode auto zero clean generated

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Engine
