module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Paths

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs

open Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC)
open ExtensionRace.Mutex (profile ProtectedOffers)
open Mutex (Protected ownerAfter)

variable {T Q : Type} [DecidableEq T] {a : Futex.Addr} {pc : Q → PC}
    {P : Control.Program AtomicWord.WithFutex.interface T Q}

abbrev AState (T Q : Type) := (T → Q) × (Mem × Mutex.Locks T Unit)

private def Held (k : Nat) (pc : Q → PC) (x : AState T Q) : Prop :=
  ∀ t, pc (x.1 t) = .held ↔ x.2.2.owner k = some t

variable {x y : AState T Q} {t : T}

private theorem unchanged (held : Held a.val pc x) (others : ∀ s, s ≠ t → y.1 s = x.1 s)
    (same : pc (y.1 t) = .held ↔ pc (x.1 t) = .held) (keep : x.2.2 = y.2.2) :
    Held a.val pc y := by
  intro s
  rw [← keep, ← held s]
  by_cases eq : s = t
  · subst s; exact same
  · rw [others s eq]

private theorem move {op : Mutex.Op} (held : Held a.val pc x)
    (offer : (mutexClient a pc P).interleave.issue x.1 t (.inr op) () y.1)
    (legal : Mutex.Transfer x.2.2.owner (t, op) y.2.2.owner) :
    Held a.val pc y ∧ ownerAfter a.val (x.2.2.owner a.val) (.inr (t, op)) = y.2.2.owner a.val := by
  obtain ⟨⟨phase, _⟩, others⟩ := offer
  cases op with
  | lock k =>
    obtain ⟨same, _, enter⟩ := phase
    subst k
    obtain ⟨free, update⟩ := (Mutex.lock_iff ..).mp legal
    refine ⟨fun s => ?_, by simp [ownerAfter, update]⟩
    by_cases eq : s = t
    · simp [eq, enter, update]
    · simp [others s eq, held s, free, update, Ne.symm eq]
  | unlock k =>
    obtain ⟨same, _, leave⟩ := phase
    subst k
    obtain ⟨owner, update⟩ := (Mutex.unlock_iff ..).mp legal
    refine ⟨fun s => ?_, by simp [ownerAfter, update]⟩
    by_cases eq : s = t
    · simp [eq, leave, update]
    · simp [others s eq, held s, owner, update, Ne.symm eq]

private theorem track (ok : Discipline a pc P) {zs} (h : (target a pc P).MTr x zs y)
    (inv : Held a.val pc x) :
    Held a.val pc y ∧ ∀ i, Protected a.val i (x.2.2.owner a.val) (Visible.events zs) := by
  induction h with
  | refl => exact ⟨inv, fun _ => trivial⟩
  | @stepL x z v zs y hz _ ih =>
    cases z with
    | env => exact hz.1.2.1.elim
    | silent t =>
      obtain ⟨⟨offer, others⟩, eq⟩ := hz.1
      have same := offer.elim ok.silent And.left
      exact eq ▸ ih (unchanged inv others same (congrArg Prod.snd eq))
    | effect t e =>
      obtain ⟨c, r, offer, ans⟩ := hz.1
      rcases c with c | op <;> rcases e with e | e
      · obtain ⟨src, dst, _⟩ := ok.plain offer.1 ans.1.1
        obtain ⟨last, guard⟩ := ih (unchanged inv offer.2 (iff_of_true dst src) ans.2)
        have owner := (inv t).mp src
        exact ⟨last, fun i => ⟨fun _ => (FutexDRF.Proofs.issuer ans.1.1).symm ▸ owner,
          ans.2 ▸ guard i⟩⟩
      · exact ans.elim
      · exact ans.elim
      · obtain ⟨rfl, legal, _⟩ := ans
        obtain ⟨next, eq⟩ := move inv offer legal
        obtain ⟨last, guard⟩ := ih next
        exact ⟨last, fun i => by simp only [Visible.events, Protected, eq]; exact guard i⟩

variable {q q' : T → Q} {m : Mem} {es : List (Mutex.WordEvent T)}

theorem protected_word (ok : Discipline a pc P) (start : Unheld pc q) {s}
    (h : Visible.Runs (target a pc P) (q, Mutex.scInitial m) es (q', s)) :
    (∀ t, pc (q' t) = .held ↔ s.2.owner a.val = some t) ∧ ∀ x, Protected a.val x none es := by
  obtain ⟨_, steps, rfl⟩ := h
  exact track ok steps (fun t => by simp [Mutex.scInitial, Mutex.free, start t])

theorem protected_offers (ok : Discipline a pc P) (start : Unheld pc q) :
    ProtectedOffers .sc (mutexClient a pc P).interleave q m := by
  intro _ _ _ t _ _ _ _ path offer obs x _
  obtain ⟨held, guard⟩ := protected_word ok start path
  exact ⟨a.val, guard x, (FutexDRF.Proofs.issuer obs).symm ▸ (held t).mp (ok.plain offer.1 obs).1⟩

variable {xs : List (XEvent T ⊕ AtomicWord.WithFutex.Extra T)} {u : Mem}
    {b c : RaceLadder.Model} {p : RaceUB.Policy}

theorem refines (ok : Discipline a pc P) (start : Unheld pc q)
    (h : ExtensionRace.WithFutex.Checked b p P.interleave q q' m xs u) :
    ExtensionRace.Runs (profile T c) (mutexClient a pc P).interleave q q'
      (payload a m) (xs.filterMap emit) (payload a u) := by
  apply (ExtensionSimulation.Mutex.protected_iff (protected_offers ok start)).mpr
  obtain ⟨l, run, _⟩ := to_mutex ok start h
  exact ⟨(_, l), run, rfl⟩

theorem publication (ok : Discipline a pc P) (start : Unheld pc q)
    (h : ExtensionRace.WithFutex.Checked b p P.interleave q q' m xs u)
    {i : Nat} (outside : ¬ RA.InSpan a.val 4 i) :
    Execution (Mutex.ByteStep i) (m i) (xs.filterMap emit) (u i) := by
  obtain ⟨_, run, _⟩ := to_mutex ok start h
  have guard := (protected_word ok start run).2 i
  rw [ExtensionRace.Mutex.run_eq] at run
  simpa [payload, outside] using Mutex.sc_publication run guard

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs
