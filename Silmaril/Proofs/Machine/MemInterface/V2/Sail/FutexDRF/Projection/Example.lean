module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Thms
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Protected

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs

open Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (pcs PC Extra)
open ExtensionRace.WithFutex (profile Checked)
open Handoff (key client start schedule discipline)

variable {b : RaceLadder.Model} {p : RaceUB.Policy} {q : Bool → PC} {m u : Mem}

theorem projected (v : Byte) : (Visible.events (schedule v)).filterMap emit =
    [.inr (false, .lock 4), .inl (.store false 0 [1]), .inr (false, .unlock 4),
     .inr (true, .lock 4), .inl (.load true 0 [v])] := rfl

private theorem peel {x y : Option Byte} {e : Mutex.WordEvent Bool} {es}
    (h : Execution (Mutex.ByteStep 0) x (e :: es) y) :
    ∃ v, Mutex.ByteStep 0 x e v ∧ Execution (Mutex.ByteStep 0) v es y := by
  cases h with | cons h rest => exact ⟨_, h, rest⟩

theorem forced_load {v : Byte}
    (h : Checked b p client.interleave (pcs .start .start) q m (Visible.events (schedule v)) u) :
    v = 1 ∧ u 0 = some 1 := by
  have run := publication discipline (by simp [Unheld, pcs]) h (i := 0) (by decide)
  rw [projected] at run
  obtain ⟨_, _, run⟩ := peel run
  obtain ⟨_, write, run⟩ := peel run
  obtain ⟨_, give, run⟩ := peel run
  obtain ⟨_, take, run⟩ := peel run
  obtain ⟨_, ⟨read, after⟩, run⟩ := peel run
  cases run
  have data := read (by change RA.InSpan 0 1 0; decide)
  change some v = _ at data
  exact ⟨Option.some.inj (data.trans (take.trans (give.trans write))),
    after.trans (take.trans (give.trans write))⟩

private theorem blocked (hole : Futex.readWord m key = none) {z y}
    (hz : (ExtensionRace.run (profile Bool .sc) client.interleave).Tr
      (pcs .start .start, (profile Bool .sc).initial m) z y) : False := by
  cases z with
  | env => exact hz.1.2.1
  | silent => exact hz.1.1.1
  | effect t e =>
    obtain ⟨c, r, ⟨offer, _⟩, ans⟩ := hz.1
    have atStart : pcs .start .start t = .start := by simp [pcs]
    change Handoff.Offer (pcs .start .start t) t c r (y.1 t) at offer
    rw [atStart] at offer
    generalize y.1 t = j at offer
    cases offer with
    | lock call =>
      cases call with
      | fast w =>
        rcases e with _ | (e | _)
        · exact ans
        · have eq : Futex.readWord m key = some w := (AtomicWord.sc_iff.mp ans.2.1).2.1
          rw [hole] at eq
          contradiction
        · exact ans

theorem missing_word (hole : Futex.readWord m key = none) {es : List (XEvent Bool ⊕ Extra Bool)} :
    Checked b p client.interleave (pcs .start .start) q m es u ↔
      q = pcs .start .start ∧ es = [] ∧ u = m := by
  rw [checked_iff discipline (by simp [Unheld, pcs])]
  constructor
  · rintro ⟨s, ⟨zs, run, rfl⟩, hu⟩
    cases zs with
    | nil => cases run; exact ⟨rfl, rfl, hu.symm⟩
    | cons z zs =>
      obtain ⟨_, first, _⟩ := Cslib.LTS.MTr.cons_iff.mp run
      exact (blocked hole first).elim
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨_, ⟨[], .refl, rfl⟩, rfl⟩

theorem abstract_acquire (m : Mem) : ExtensionRace.Runs (ExtensionRace.Mutex.profile Bool b)
    (mutexClient key id client).interleave (pcs .start .start) (pcs .held .start)
    (payload key m) [.inr (false, .lock 4)] (payload key m) := by
  apply (ExtensionSimulation.Mutex.protected_iff
    (protected_offers discipline (by simp [Unheld, pcs]))).mpr
  let l : Mutex.Locks Bool Unit := ⟨Function.update (fun _ => none) 4 (some false), ()⟩
  refine ⟨(_, l), ⟨[.effect false (.inr (false, .lock 4))], .single _ ?_, rfl⟩, rfl⟩
  refine ⟨⟨.inr (.lock 4), (), ⟨?_, fun t ne => by cases t <;> simp_all [pcs]⟩, rfl,
    (Mutex.lock_iff ..).mpr ⟨rfl, rfl⟩, rfl⟩, trivial⟩
  exact ⟨⟨rfl, by change PC.start ≠ PC.held; decide, rfl⟩, _, _, Handoff.Offer.lock (.fast 0)⟩

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs
