module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Control
import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {addr : Bool → BitVec 64} {q q' : State} {s v : RA.State Thread}

/-- No message can introduce a new byte value in this litmus, regardless of layout. -/
private def Binary (b : Byte) : Prop := b = 0 ∨ b = 1

private def InRange : Registers → Prop
  | .ready => True
  | .first b => Binary b
  | .both b c => Binary b ∧ Binary c

private structure Bounded (q : State) (s : RA.State Thread) : Prop where
  values : ∀ src x b, RA.atView s src x = some b → Binary b
  regs : ∀ i, InRange (q.regs i)

private theorem Bounded.store (g : Bounded q s) (i : Bool) (a k : Nat) :
    Bounded (q.post i) (RA.store s (.writer i) a [1] k) := by
  refine ⟨?_, g.regs⟩
  intro src x b hb
  by_cases eq : src x = k
  · have hit : entryByte a [1] x = some b := by simpa [RA.atView, RA.store, eq] using hb
    by_cases same : a = x
    · right; simpa [entryByte, same] using hit.symm
    · have outside : ¬ RA.InSpan a 1 x := by unfold RA.InSpan; omega
      rw [(RA.entry_none a [1] x).mpr outside] at hit
      cases hit
  · exact g.values src x b (by simpa [RA.atView, RA.store, eq] using hb)

private theorem Bounded.read (g : Bounded q s) {src : RA.View} {a : Nat} {b : Byte}
    (h : readMem (RA.atView s src) a 1 = some [b]) : Binary b := by
  apply g.values src a b
  cases hb : RA.atView s src a <;> simp [readMem, hb] at h ⊢
  exact h

private theorem Bounded.receive (g : Bounded q s) (i : Bool) (r : Registers)
    (a : Nat) (b : Byte) (src : RA.View) (ok : InRange r) :
    Bounded (q.receive i r) (RA.load s (.reader i) a [b] src) := by
  refine ⟨g.values, ?_⟩
  intro j
  by_cases eq : j = i
  · simpa [State.receive, eq] using ok
  · simpa [State.receive, eq] using g.regs j

private theorem Bounded.tick {e : XEvent Thread} (g : Bounded q s)
    (hc : Step addr q e q') (hm : RA.Step s e v) : Bounded q' v := by
  cases hc with
  | store i _ => cases hm; exact g.store i _ _
  | first i b _ =>
    cases hm with
    | load _ _ _ _ data _ => exact g.receive i _ _ _ _ (g.read data)
  | second i b c prev =>
    cases hm with
    | load _ _ _ _ data _ =>
      have seen := g.regs i
      rw [prev] at seen
      exact g.receive i _ _ _ _ ⟨seen, g.read data⟩

private theorem Bounded.run {es : List (XEvent Thread)} (g : Bounded q s)
    (hc : Execution (Step addr) q es q') (hm : Execution RA.Step s es v) : Bounded q' v := by
  induction hc generalizing s with
  | nil => cases hm; exact g
  | cons tr _ ih => cases hm with
    | cons h rest => exact ih (g.tick tr h) rest

theorem two_forbidden (b : Model) (addr : Bool → BitVec 64) :
    twoResult ∉ results (Runs b (program addr) start) := by
  rintro ⟨q, es, u, run, _, result⟩
  obtain ⟨hc, _, hm, _⟩ := (RA.runs_iff ..).mp (base_to_ra run)
  have init : Bounded start (RA.initial Litmus.zeroMem) := by
    refine ⟨?_, fun _ => trivial⟩
    intro src x val h
    by_cases hz : src x = 0
    · left; simpa [RA.atView, RA.initial, Litmus.zeroMem, hz] using h.symm
    · simp [RA.atView, RA.initial, hz] at h
  have bounded := (init.run (steps hc) hm).regs false
  have : q.regs false = .both 1 2 := congrArg Prod.fst result
  rw [this] at bounded
  exact (by decide : ¬ ((2 : Byte) = 0 ∨ (2 : Byte) = 1)) bounded.2

/-- After a reachable fault even a completion test admits both anomalous replies. -/
theorem two_of_fault {b : Model} {p : RaceUB.Policy} (h : Fault b p (program addr) start Litmus.zeroMem) :
    twoResult ∈ results (Checked b p (program addr) start) :=
  ⟨⟨fun _ => true, fun _ => .both 1 2⟩, [], Litmus.zeroMem, .inl h,
    fun _ => ⟨rfl, 1, 2, rfl⟩, rfl⟩

theorem conflict_fault : Fault .sc .conflict (program address) start Litmus.zeroMem := by
  refine ⟨[.store (.writer false) 0 [1]], .load (.reader false) 0 [1], _, _,
    schedule (.cons (.store _ false rfl) (.cons (.first _ false 1 rfl) (.nil _))),
    .cons (.store ..) (.nil _), by decide, by decide⟩

theorem aliased_fault (b : Model) : Fault b .writesOnly (program aliased) start Litmus.zeroMem := by
  have conflict : Fault .sc .writesOnly (program aliased) start Litmus.zeroMem :=
    ⟨[.store (.writer false) 0 [1]], .store (.writer true) 0 [1], _, _,
      schedule (.cons (.store _ false rfl) (.cons (.store _ true rfl) (.nil _))),
      .cons (.store ..) (.nil _), by decide, by decide⟩
  cases b with
  | sc => exact conflict
  | tso => exact fault_sc_to_tso conflict
  | ra => exact fault_tso_to_ra (fault_sc_to_tso conflict)

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Proofs
