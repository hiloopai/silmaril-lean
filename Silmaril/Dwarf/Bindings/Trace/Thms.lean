module

public import Silmaril.Dwarf.Bindings.Trace.Defs
public import Silmaril.Dwarf.Bindings.Inline.Thms
import Silmaril.Proofs.Dwarf.Bindings.Trace

public section
namespace Silmaril.Dwarf.Bindings.Trace

variable {i : Input} {t : Line.Table} {rows : List Binding} {key : Key} {x : Sample}

theorem table_sound (ok : table i = .ok t) :
    Bound i ∧ Compatible i t ∧ ∃ start rest, i.line.sections .line = some start.data ∧
      start.pos = i.stmtList ∧ start.limit = start.data.size ∧ Line.Encodes i.line start t rest :=
  Proofs.Dwarf.Bindings.Trace.table_sound ok

theorem checkCalls_sound {ids : List DieId} {points : List Point}
    (ok : checkCalls i t ids points = .ok ()) :
    ids.length = points.length ∧ ∀ pair ∈ ids.zip points, CallTrue i t pair.1 pair.2 :=
  Proofs.Dwarf.Bindings.Trace.checkCalls_sound ok

theorem checkLine_sound (ok : checkLine t x = .ok ()) : LineTrue t x :=
  Proofs.Dwarf.Bindings.Trace.checkLine_sound ok

theorem check_sound (all : Inline.Complete i.cat i.profile i.sections.tables i.pin i.scopes rows)
    (ok : check i rows t key x = .ok ()) : At i rows t key x :=
  Proofs.Dwarf.Bindings.Trace.check_sound all ok

theorem validate_sound {xs : List Sample} (ok : Trace.validate i key xs = .ok ()) :
    Trace.Correct i key xs :=
  Proofs.Dwarf.Bindings.Trace.validate_sound ok

theorem first_failure {xs : List Sample} {index pc : Nat} {reason : CheckError}
    (err : Trace.validate i key xs = .error (.sample index pc reason)) :
    ∃ bs tab before x after, Inline.Complete i.cat i.profile i.sections.tables i.pin i.scopes bs ∧
      table i = .ok tab ∧ xs = before ++ x :: after ∧ index = before.length ∧ pc = x.pc ∧
      check i bs tab key x = .error reason ∧ ∀ a ∈ before, At i bs tab key a :=
  Proofs.Dwarf.Bindings.Trace.first_failure err

end Silmaril.Dwarf.Bindings.Trace
end
