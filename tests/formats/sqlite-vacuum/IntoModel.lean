module

import Silmaril.Machine.SQLite.Session.VacuumInto.Model.Thms
meta import Silmaril.Machine.SQLite.Session.VacuumInto.Model.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Machine.SQLite
open Session.VacuumInto.Model

private def limits : BTree.Wire.Tree.Limits := ⟨64, 4, 1024, 4⟩

private def check (source : Bytes) (existing : Bool) : Except String ByteArray := do
  let i : Input := { source, existing }
  let prior := if existing then some (Object.target, 0) else none
  unless resolve i.initial "out" == prior.map Prod.fst && i.opened.prior == prior do
    throw "initial binding"
  for peer in [Locking.Hold.none, .shared, .reserved] do
    unless ({ i with peer } : Input).reader? == some .shared do throw "compatible reader"
  for peer in [Locking.Hold.pending, .exclusive true, .exclusive false] do
    let blocked := { i with peer }
    let .error (.statement, none) := run { blocked with autocommit := false } limits
      | throw "transaction reached open"
    let .error (.sourceBusy d (.present .target 0), some w) := run blocked limits
      | throw "BUSY"
    unless d.prior == prior && w.target == some blank && w.log.isEmpty &&
        blocked.store w.target () "out" == some [] do throw "busy residue"
  let .error (.preparation _ (.present .target 0), some w) :=
      run { i with source := ⟨ByteArray.empty⟩ } limits | throw "invalid source"
  unless w.log.isEmpty && w.target == some blank do throw "published on failure"
  let .ok s := run i limits | throw "guarded installation"
  let w := (i.publish s.c.bytes.data).2
  let [.attempt sent, .ack .installed] := w.log | throw "publication log"
  unless sent == Session.VacuumInto.attempt s.a s.c && s.a.snapshot == source do
    throw "source or attempt substitution"
  let store := i.store w.target
  unless store () "src" == some source.data.data.toList &&
      store () "out" == some s.c.bytes.data.data.toList do throw "installed store"
  for path in ["src", "out"] do
    let (.ok header, _) := ((Spec.Vfs.readOp () path 0 16).fold Spec.Vfs.storeHandler).run store
      | throw "typed VFS read"
    unless header == source.data.data.toList.take 16 do throw "SQLite header"
  let some actual := s.host.image 3 .target | throw "missing destination"
  let .ok _ := Vacuum.Detached.replay s.c.before ⟨actual⟩ i.call.request | throw "actual replay"
  return actual

/-- Streams carry only the fixture and the checked result. No paths or host reports. -/
public def main : IO Unit := do
  let source := Bytes.mk (← (← IO.getStdin).readBinToEnd)
  let created ← IO.ofExcept (check source false)
  let existing ← IO.ofExcept (check source true)
  unless existing == created do throw (IO.userError "different installed bytes")
  (← IO.getStdout).write created
