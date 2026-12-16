module

import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex.Thms
import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex.Thms
import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Thms
import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Thms
import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Thms

/-! Detector checks and separate witnesses using the typed schedulers. -/

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace

open V2.X86 Silmaril.X86.MemoryModel.Tso

private def key : Sail.Futex.Addr := ⟨4, by decide, by decide⟩
private def w : XEvent Nat := .store 0 8 [1, 1]
private def r : XEvent Nat := .load 1 9 [1]

-- Changing the key or deleting the mutex events loses the HB path.
private def protectedRead (k : Nat) : List (Sail.Mutex.WordEvent Nat) :=
  [.inr (0, .lock 4), .inl w, .inr (0, .unlock 4), .inr (1, .lock k), .inl r]

example : RaceUB.clean .conflict [] (actions Sail.Mutex.sync (protectedRead 4)) = true := by decide
example : RaceUB.clean .conflict [] (actions Sail.Mutex.sync (protectedRead 5)) = false := by decide
example : RaceUB.clean .conflict []
    ((Extension.expand (fun _ => []) (protectedRead 4)).map RaceUB.Action.mem) = false := by decide

-- Neither selection nor a successful return supplies an acquire.
private def awakened : List (XEvent Nat ⊕ Sail.Futex.Event Nat) :=
  [.inr (.wait 1 key 2 .pending), .inl w, .inr (.wake 0 key 1 1),
   .inr (.resume 1 key .woken), .inl r]

example : actions Futex.sync awakened = [.mem w, .mem r] := rfl
example : RaceUB.clean .writesOnly [] (actions Futex.sync awakened) = true := by decide
example : RaceUB.clean .conflict [] (actions Futex.sync awakened) = false := by decide

-- After a return, only the successful CAS imports the released payload.
private def retry (old : Sail.Futex.Word) : List (XEvent Nat ⊕ Sail.AtomicWord.WithFutex.Extra Nat) :=
  [.inr (.inr (.wait 1 key 2 .pending)), .inl w,
   .inr (.inl ⟨0, Sail.AtomicWord.unlock key, 2⟩),
   .inr (.inr (.wake 0 key 1 1)), .inr (.inr (.resume 1 key .woken)),
   .inr (.inl ⟨1, Sail.AtomicWord.fast key, old⟩), .inl r]

example : RaceUB.clean .conflict [] (actions WithFutex.sync (retry 0)) = true := by decide
example : RaceUB.clean .conflict [] (actions WithFutex.sync (retry 2)) = false := by decide

-- A two-byte plain store starting outside the word can still overlap it.
example : ¬ (∀ x, RaceUB.Covers (.store 0 3 [0, 1] : XEvent Nat) x → Data (· = key) x) :=
  fun bad => bad 4 (by unfold RaceUB.Covers; decide) key rfl (by decide)

example {Q : Type} (P : Control.Program (Extension.sum x86Interface Sail.Futex.interface) Nat Q)
    (q : Q) (m : Mem) (slots : Sail.Futex.Slots Nat) (next) (selected : slots 1 = .selected key) :
    ¬ (run (Futex.profile Nat .sc) P).Tr (q, m, slots) (.silent 1) next :=
  fun h => nomatch selected.symm.trans h.2

-- The memory-only WW fault gap survives even in the mutex vocabulary.
example : ∃ P : Control.Program Sail.Mutex.interface Bool Nat,
    Fault (Mutex.profile Bool .tso) Sail.Mutex.sync .writesOnly P 0 Litmus.zeroMem ∧
    ¬ Fault (Mutex.profile Bool .sc) Sail.Mutex.sync .writesOnly P 0 Litmus.zeroMem := by
  obtain ⟨P, tso, sc⟩ := RaceLadder.ww_fault_gap
  exact ⟨P.map (Extension.inl x86Interface Sail.Mutex.api),
    (memory_fault (Mutex.maps .tso)).mpr tso, fun h => sc ((memory_fault (Mutex.maps .sc)).mp h)⟩

-- The actual extended morphism lifts either policy, even when waiters remain.
example {T Q : Type} [DecidableEq T] {P : Control.Program Sail.AtomicWord.WithFutex.interface T Q}
    {q q' : Q} {p : RaceUB.Policy} {m u : Mem} {es : List (XEvent T ⊕ Sail.AtomicWord.WithFutex.Extra T)}
    (h : WithFutex.Checked .sc p P q q' m es u) : WithFutex.Checked .tso p P q q' m es u :=
  checked_mono (replay_of_hom (M := WithFutex.profile T .sc) (N := WithFutex.profile T .tso)
    Sail.AtomicWord.WithFutex.scToTso rfl (fun _ _ ready => ready)
    (fun _ _ eq => congrArg (xembed (Tid := T)) eq)) h

section Fragment

open Sail.AtomicWord.WithFutex (fragment pcs schedule)

private theorem separate (a : Sail.Futex.Addr) :
    WithFutex.Separated (· = a) (fragment (T := Bool) a).interleave := by
  apply Reservation.interleave
  constructor
  · intro q t c r b e issue
    cases issue
  · intro q t c r b issue
    cases issue <;> first | rfl | trivial

-- A real RA handoff, including a matching wait and wake, reaches SC
-- conflict-UB with the same word and final heap. The fragment itself
-- has no plain offers, so the fault branch cannot supply the witness.
private theorem safe (a : Sail.Futex.Addr) (b : RaceLadder.Model) (p : RaceUB.Policy)
    (m : Mem) : ¬ Fault (WithFutex.profile Bool b) WithFutex.sync p
      (fragment a).interleave (pcs .start .start) m := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, issue, _⟩
  have noPlain {pc t c r pc'} (offer : (fragment (T := Bool) a).issue pc t (.inl c) r pc') : False :=
    by cases offer
  exact noPlain issue.1

example (m : Mem) (a : Sail.Futex.Addr) (free : Sail.Futex.readWord m a = some 0) :
    ∃ u, Runs (WithFutex.profile Bool .sc) (fragment a).interleave (pcs .start .start)
      (pcs .done .held) m (Visible.events (schedule a)) u ∧ Sail.Futex.readWord u a = some 2 := by
  obtain ⟨v, path, _, held⟩ := Sail.AtomicWord.WithFutex.ra_handoff free
  have ra : Runs (WithFutex.profile Bool .ra) (fragment a).interleave (pcs .start .start)
      (pcs .done .held) m (Visible.events (schedule a)) (RA.finalMem v) := by
    unfold Runs
    rw [WithFutex.run_ra]
    exact ⟨(v, Sail.Futex.empty), ⟨schedule a, path, rfl⟩, rfl⟩
  have ww := base_to_checked (sync := WithFutex.sync) (p := .writesOnly) ra
  exact ⟨_, (checked_iff_of_no_fault (safe a .sc .conflict m)).mp
    (WithFutex.ra_to_conflict (separate a) ww), held⟩

end Fragment

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace
