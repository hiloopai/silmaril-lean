module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Proofs

open Silmaril.X86.MemoryModel.Tso V2.X86
open AtomicWord.WithFutex (pcs PC)
open ExtensionRace.WithFutex (profile Checked)
open Futex (empty)

theorem discipline : Discipline key id client := by
  constructor
  · intro _ _ _ h; exact h.elim
  · intro q t c r q' e issue obs
    cases issue with
    | lock h => cases h
    | write | read =>
      refine ⟨rfl, rfl, ?_⟩
      cases obs
      intro x hx bad
      change 0 ≤ x ∧ x < 1 at hx
      change 4 ≤ x ∧ x < 8 at bad
      omega
  · intro _ _ _ _ _ issue
    cases issue with | lock h => exact h

private theorem left {p q r : PC} {c v} (h : Offer p false c v q) :
    client.interleave.issue (pcs p r) false c v (pcs q r) :=
  ⟨h, fun t ne => by cases t <;> simp_all [pcs]⟩

private theorem right {p q r : PC} {c v} (h : Offer p true c v q) :
    client.interleave.issue (pcs r p) true c v (pcs r q) :=
  ⟨h, fun t ne => by cases t <;> simp_all [pcs]⟩

private theorem update (t : Bool) (c : AtomicWord.Cmd) (w : Futex.Word) (m : Mem)
    (h : Futex.readWord m c.addr = some w) :
    AtomicWord.sc t c w ⟨t, c, w⟩ m (AtomicWord.put m c.addr (c.next w)) :=
  AtomicWord.sc_iff.mpr ⟨rfl, h, rfl⟩

theorem handoff :
    ∃ u, u 0 = some 1 ∧ Futex.readWord u key = some 2 ∧ ∀ b p, Checked b p client.interleave
      (pcs .start .start) (pcs .done .held) start (Visible.events (schedule 1)) u := by
  let m := AtomicWord.put start key 1
  let n := AtomicWord.put m key 2
  let d := writeMem n 0 [1]
  let r := AtomicWord.put d key 0
  let u := AtomicWord.put r key 2
  have data : u 0 = some 1 := by
    rw [show u = AtomicWord.put r key 2 from rfl, AtomicWord.put_frame _ _ _ _ (by decide),
      show r = AtomicWord.put d key 0 from rfl, AtomicWord.put_frame _ _ _ _ (by decide)]
    rfl
  have kept : Futex.readWord d key = some 2 := by
    change Futex.readWord n key = some 2
    exact AtomicWord.read_put ..
  let w := Function.update empty true (.pending key)
  let v := Futex.select w key {true}
  have selected : Futex.Selection w key 1 {true} := by
    refine ⟨?_, by simp, .inl (by simp)⟩
    simp [w]
  have resumed : empty = Function.update v true .idle := by
    funext t; cases t <;> simp [v, w, Futex.select, empty]
  refine ⟨u, data, AtomicWord.read_put .., fun b p => (checked_iff discipline (by simp [Unheld, pcs])).mpr ?_⟩
  refine ⟨(u, empty), ⟨schedule 1, ?_, rfl⟩, rfl⟩
  refine .stepL (s2 := (pcs .held .start, m, empty)) ?_ ?_
  · exact ⟨⟨_, _, left (.lock (.fast 0)), rfl, update _ _ _ _ (AtomicWord.read_put ..), rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .held .slow, m, empty)) ?_ ?_
  · have miss := update true (AtomicWord.fast key) 1 m (AtomicWord.read_put ..)
    change AtomicWord.sc _ _ _ _ _ (AtomicWord.put m key 1) at miss
    rw [AtomicWord.put_back (AtomicWord.read_put start key 1)] at miss
    exact ⟨⟨_, _, right (.lock (.fast 1)), rfl, miss, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .held .wait, n, empty)) ?_ ?_
  · exact ⟨⟨_, _, right (.lock (.slow 1)), rfl, update _ _ _ _ (AtomicWord.read_put ..), rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .held .blocked, n, w)) ?_ ?_
  · exact ⟨⟨_, _, right (.lock .pending), .wait .., ⟨rfl, AtomicWord.read_put .., rfl⟩, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .held .blocked, d, w)) ?_ ?_
  · exact ⟨⟨_, _, left .write, rfl, ⟨.store _ _ rfl _ _, rfl, rfl, rfl⟩, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .wake .blocked, r, w)) ?_ ?_
  · exact ⟨⟨_, _, left (.lock (.unlock 2)), rfl, update _ _ _ _ kept, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .done .blocked, r, v)) ?_ ?_
  · exact ⟨⟨_, _, left (.lock (.wake 1)), .wake .., ⟨rfl, {true}, selected, rfl, rfl⟩, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .done .slow, r, empty)) ?_ ?_
  · exact ⟨⟨_, _, right (.lock .resume), .resume .., ⟨by simp [v, Futex.select], resumed⟩, rfl⟩, trivial⟩
  refine .stepL (s2 := (pcs .done .held, u, empty)) ?_ ?_
  · exact ⟨⟨_, _, right (.lock (.slow 0)), rfl, update _ _ _ _ (AtomicWord.read_put ..), rfl⟩, trivial⟩
  let val : ReadResult 1 0 := ⟨fun _ => 1, Fin.elim0⟩
  refine .single _ ⟨⟨_, _, right (.read (.ok val)), rfl, ⟨.load _ _ rfl val, ?_⟩, rfl⟩, trivial⟩
  apply (Bridge.scHandler_read_ok _ _ _ rfl ..).mpr
  refine ⟨rfl, ?_⟩
  change readMem u 0 1 = some [1]
  simp [readMem, data]

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Proofs
