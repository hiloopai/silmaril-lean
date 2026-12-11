module

public import Silmaril.Machine.SQLite.Session.VacuumInto.Defs
public import Silmaril.Formats.Sqlite.Vacuum.Detached.Thms
import Silmaril.Proofs.Machine.SQLite.Session.VacuumInto

public section
namespace Silmaril.Machine.SQLite.Session.VacuumInto

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum Publication

variable {Key : Type} {q : Call Key} {d : Opened Key} {a : Admitted q d}
  {l : BTree.Wire.Tree.Limits} {c : Candidate a l} {report : Option (Receipt Key)}

theorem transaction (h : q.autocommit = false) : preflight q = .error .statement := by
  simp [preflight, h]

theorem Admitted.distinct (a : Admitted q d) : d.file ≠ a.locked := by
  rw [a.selected]
  exact a.empty.2.1

theorem Rely.origin {r : Receipt Key} {h : Host Key} {acquired entry done : Nat}
    (host : Rely a r h acquired entry done) :
    (h.prior = none ∨ h.prior = some (d.file, 0)) ∧ h.image 0 d.file = some ByteArray.empty := by
  rw [host.opened.1]
  exact ⟨a.empty.2.2.1, host.opened.2⟩

theorem busy [DecidableEq Key] (o : Eligible q ∧ EmptyDestination q d) (residue : Residue Key) :
    admit o (.busy residue) = .error (.sourceBusy d residue) := rfl

/-- A failed statement that created an empty file cannot be explained by
a lawful inner refusal starting from absence. -/
theorem created_not_refusal (sent : Attempt) (why : NotPublished) (next : Option ByteArray) :
    ¬ (Ack.refused why).Valid sent none (some ByteArray.empty) next := by
  intro h
  cases h.1

theorem refused [DecidableEq Key] {r : Receipt Key} {why : NotPublished}
    (h : Matches a c r) (hr : r.reply = .refused why) :
    finish a c (some r) = .error (.publicationRefused why r.residue) := by
  cases r
  cases hr
  simp [finish, h]

theorem missing [DecidableEq Key] (a : Admitted q d) (c : Candidate a l) :
    finish a c none = .error .unconfirmed := rfl

/-- The actual final destination replays against the held source and
effective request, conditional on the host interval and receipt laws. -/
theorem Installed.replay (ok : Installed a c report) {h : Host Key} {acquired entry done : Nat}
    (host : Rely a ok.receipt h acquired entry done) :
    h.resolve done d.path = some d.file ∧ d.file ≠ h.selected done ∧
    h.image done (h.selected done) = some a.snapshot.data ∧
    h.image entry d.file = some ByteArray.empty ∧
    ∃ actual : Bytes, h.image done d.file = some actual.data ∧ actual = c.bytes ∧
      ∃ r : Detached.Replay c.before actual h.request, Detached.replay c.before actual h.request = .ok r :=
  Proofs.Machine.SQLite.Session.VacuumInto.replay ok host

end Silmaril.Machine.SQLite.Session.VacuumInto
