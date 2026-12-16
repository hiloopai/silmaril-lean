module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Steps
public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs

open Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC Extra)
open ExtensionRace (run Runs)
open ExtensionRace.WithFutex (profile Checked)

variable {T Q : Type} {a : Futex.Addr} {pc : Q → PC}
    {P : Control.Program AtomicWord.WithFutex.interface T Q}

private theorem events (zs : List (Control.Tick T (XEvent T ⊕ Extra T))) :
    Visible.events (zs.map tick) = (Visible.events zs).filterMap emit := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | env | silent => exact ih
    | effect t e => cases h : emit e <;> simp [tick, Visible.events, h, ih]

variable [DecidableEq T] {x y : State T Q} {w : Mutex.Owners T}

private theorem path (ok : Discipline a pc P) {zs}
    (h : (run (profile T .sc) P.interleave).MTr x zs y) (inv : Owns a pc x w) :
    ∃ v, Owns a pc y v ∧ (target a pc P).MTr (project a x w) (zs.map tick) (project a y v) := by
  induction h generalizing w with
  | refl => exact ⟨w, inv, .refl⟩
  | stepL hz _ ih =>
    obtain ⟨_, next, first⟩ := step ok inv hz
    obtain ⟨v, last, rest⟩ := ih next
    exact ⟨v, last, .stepL first rest⟩

variable {b : RaceLadder.Model} {p : RaceUB.Policy} {q q' : T → Q} {m u : Mem}
    {es : List (XEvent T ⊕ Extra T)}

theorem to_mutex (ok : Discipline a pc P) (start : Unheld pc q)
    (h : Checked b p P.interleave q q' m es u) :
    ∃ l : Mutex.Locks T Unit,
      Visible.Runs (run (ExtensionRace.Mutex.profile T .sc) (mutexClient a pc P).interleave)
        (q, Mutex.scInitial (payload a m)) (es.filterMap emit) (q', payload a u, l) ∧
      (∀ t, pc (q' t) = .held ↔ l.owner a.val = some t) := by
  obtain ⟨s, ⟨zs, runs, rfl⟩, hu⟩ := (FutexDRF.checked_iff ok start).mp h
  obtain ⟨v, last, abstractRun⟩ := path ok runs (w := fun _ => none) (FutexDRF.Proofs.initial start)
  change s.1 = u at hu
  subst u
  exact ⟨⟨v, ()⟩, ⟨_, abstractRun, events zs⟩, last.held⟩

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs
