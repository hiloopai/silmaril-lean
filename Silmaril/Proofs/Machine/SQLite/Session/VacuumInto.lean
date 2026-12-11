module

public import Silmaril.Machine.SQLite.Session.VacuumInto.Defs

public section
namespace Silmaril.Proofs.Machine.SQLite.Session.VacuumInto

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum
open Silmaril.Machine.SQLite.Session.VacuumInto

variable {Key : Type} {q : Call Key} {d : Opened Key} {a : Admitted q d}
  {l : BTree.Wire.Tree.Limits} {c : Candidate a l} {report : Option (Receipt Key)}

theorem replay (ok : Installed a c report) {h : Host Key} {acquired entry done : Nat}
    (host : Rely a ok.receipt h acquired entry done) :
    h.resolve done d.path = some d.file ∧ d.file ≠ h.selected done ∧
    h.image done (h.selected done) = some a.snapshot.data ∧
    h.image entry d.file = some ByteArray.empty ∧
    ∃ actual : Bytes, h.image done d.file = some actual.data ∧ actual = c.bytes ∧
      ∃ r : Detached.Replay c.before actual h.request, Detached.replay c.before actual h.request = .ok r := by
  obtain ⟨_, sent, valid⟩ := ok.aligned
  rw [ok.installed, sent] at valid
  obtain ⟨selected, _, snapshot⟩ := host.source done (host.order.1.trans host.order.2) (le_refl done)
  rw [selected, host.effective]
  exact ⟨host.destination done (le_refl done), a.selected.symm ▸ a.empty.2.1, snapshot,
    host.initial.trans valid.1, c.bytes, host.finalImage.trans valid.2.1, rfl, c.checked, c.replayed⟩

end Silmaril.Proofs.Machine.SQLite.Session.VacuumInto
