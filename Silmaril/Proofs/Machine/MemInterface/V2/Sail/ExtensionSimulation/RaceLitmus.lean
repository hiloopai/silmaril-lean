module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Race.Litmus.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Proofs

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.MemoryModel.Tso.Litmus (zeroMem)
open ExtensionRace (Fault Runs base_to_checked checked_iff_of_no_fault)

variable {T F Q : Type} {A : Interface.{0, 0}} [DecidableEq T] [Subsingleton T]

theorem single_safe {M : ExtensionRace.Profile A T F} {sync : ExtensionRace.Edges T F}
    {P : Control.Program (Extension.sum V2.X86.x86Interface A) T Q}
    {q : Q} {m : Mem} {p : RaceUB.Policy} : ¬ Fault M sync p P q m := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, bad⟩
  obtain ⟨_, _, mid, _, _, ne⟩ := (RaceUB.detects_iff ..).mp bad
  exact ne (RaceUB.hb_same_thread mid (Subsingleton.elim _ _))

open ExtensionRace.Futex in
theorem wait_checked_gap (p : RaceUB.Policy) :
    Checked .tso p wait 0 2 zeroMem waitWord (writeMem zeroMem 0 [1]) ∧
      ¬ Checked .ra p wait 0 2 zeroMem waitWord (writeMem zeroMem 0 [1]) := by
  constructor
  · apply base_to_checked
    unfold Runs
    rw [run_tso]
    obtain ⟨slots, h⟩ := wait_tso
    exact ⟨(_, slots), h, rfl⟩
  · intro h
    obtain ⟨v, hh, _⟩ := (checked_iff_of_no_fault single_safe).mp h
    rw [run_ra] at hh
    exact wait_not_ra v hh

open ExtensionRace.AtomicWord in
theorem update_checked_gap (p : RaceUB.Policy) :
    let u := Sail.AtomicWord.put (writeMem zeroMem 0 [1]) key 0
    Checked .sc p update 0 2 zeroMem updateWord u ∧
      Checked .tso p update 0 2 zeroMem updateWord u ∧
      ¬ Checked .ra p update 0 2 zeroMem updateWord u := by
  have sc : Checked .sc p update 0 2 zeroMem updateWord
      (Sail.AtomicWord.put (writeMem zeroMem 0 [1]) key 0) := by
    apply base_to_checked
    unfold Runs
    rw [run_eq]
    exact ⟨_, update_sc, rfl⟩
  refine ⟨sc, ExtensionRace.checked_mono AtomicWord.sc_tso_replay sc, fun h => ?_⟩
  obtain ⟨v, hh, _⟩ := (checked_iff_of_no_fault single_safe).mp h
  rw [run_eq] at hh
  exact update_not_ra v hh

open ExtensionRace.WithFutex Sail.AtomicWord.WithFutex in
theorem checked_handoff {m : Mem} {a : Sail.Futex.Addr} (free : Sail.Futex.readWord m a = some 0) :
    ∃ u, Sail.Futex.readWord u a = some 2 ∧
      ∀ b p, Checked b p (fragment a).interleave (pcs .start .start) (pcs .done .held)
        m (Visible.events (schedule a)) u := by
  obtain ⟨u, path, held⟩ := sc_handoff free
  refine ⟨u, held, fun b p => (WithFutex.fragment_iff a _ _).mpr ?_⟩
  unfold Runs
  rw [run_sc]
  exact ⟨(u, Sail.Futex.empty), ⟨schedule a, path, rfl⟩, rfl⟩

section Mixed

open ExtensionRace.WithFutex
open Sail.Futex (empty)

theorem mixed_sep : Separated (· = channel) mixed := by
  constructor
  · intro q t c r b e issue obs x hx a ha covered
    subst a
    cases issue <;> cases obs <;>
      change 0 ≤ x ∧ x < 1 at hx <;> change 4 ≤ x ∧ x < 8 at covered <;> omega
  · intro q t c r b issue
    cases issue <;> rfl

theorem pending_prefix :
    ∃ v, Visible.Runs (ExtensionRace.run (profile Bool .tso) mixed)
      (0, Sail.Futex.tsoInitial zeroMem) pre (3, v) ∧
      v.1.buffer false ≠ [] ∧ v.2 false = .pending channel ∧ v.2 true = .idle := by
  rw [run_tso]
  let L := Sail.AtomicWord.WithFutex.run (Sail.AtomicWord.tsoModel Bool) XState.memory mixed
  let s := enqueue (xembed zeroMem) false 0 [1]
  let u := { s with memory := Sail.AtomicWord.put zeroMem channel 1 }
  let slots := Function.update empty false (.pending channel)
  have wr : L.Tr (0, Sail.Futex.tsoInitial zeroMem) (.effect false (.inl (.store false 0 [1])))
      (1, s, empty) :=
    ⟨⟨_, _, Offer.first, rfl,
      ⟨.store _ _ rfl _ _, rfl, rfl, _, _, .refl, .store .., .refl⟩, rfl⟩, trivial⟩
  have cas : L.Tr (1, s, empty) (.effect true (.inr (.inl ⟨true, Sail.AtomicWord.fast channel, 0⟩)))
      (2, u, empty) :=
    ⟨⟨_, _, Offer.acquire, rfl, Sail.AtomicWord.tso_iff.mpr ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, trivial⟩
  have park : L.Tr (2, u, empty) (.effect false (.inr (.inr (.wait false channel 1 .pending))))
      (3, u, slots) :=
    ⟨⟨_, _, Offer.park, .wait .., ⟨rfl, Sail.AtomicWord.read_put .., rfl⟩, rfl⟩, trivial⟩
  exact ⟨(u, slots), ⟨_, .stepL wr (.stepL cas (.stepL park .refl)), rfl⟩, by decide, rfl, rfl⟩

theorem mixed_fault :
    Fault (profile Bool .tso) sync .writesOnly mixed 0 zeroMem ∧
      Fault (profile Bool .ra) sync .writesOnly mixed 0 zeroMem := by
  obtain ⟨v, path, _, _, idle⟩ := pending_prefix
  have fault : Fault (profile Bool .tso) sync .writesOnly mixed 0 zeroMem :=
    ⟨pre, 3, v, true, store, .ok (), .store true 0 [1], 4, path, idle, Offer.second,
      .store _ _ rfl _ _, by decide, by decide⟩
  exact ⟨fault, ExtensionRace.fault_mono (WithFutex.tso_ra_replay mixed_sep) fault⟩

end Mixed

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Proofs
