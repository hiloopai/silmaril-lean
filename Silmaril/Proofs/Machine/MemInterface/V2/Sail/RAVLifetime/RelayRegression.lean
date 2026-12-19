module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay

/-! Clients of the serial extension of Neel Krishnaswami's handoff.
The frame at 9 is initially stale. The handoff at 8 spends generation 7. -/

namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Regression
open _root_.SSA (FMap Val)
open _root_.SSA.Nom _root_.SSA.RAV
open LifetimeOwnership RaceUB
open Silmaril.X86.MemoryModel.Tso (Byte Execution xembed)
open SchedulerRA (value)

private def c : Cell := ⟨8, 7⟩
private def frame : History := wr FMap.empty 9 5 (by decide) (value 42) .zero
private def heap : Alloc.Heap := ⟨SchedulerRA.single 9 42, ⟨[⟨⟨9, 1⟩, 1, 6⟩], 7⟩⟩
private def jobs : List Job := [(20, 255), (21, 181), (22, 7)]
private def trace := relay c 42 7 jobs
private def inc (w : Nat) : Data := initial (SSA.RA.View.zero.set 8 w) frame

private theorem fresh {x : Nat} (ne : x ≠ 9) : Fresh (initial .zero frame) x := by
  refine fresh_initial.2 ⟨by simp [SSA.RA.View.supp_zero], fun hx => ?_⟩
  have e := supp_wr_subset FMap.empty 9 5 (by decide) (value 42) .zero hx
  dsimp only [value] at e
  simp [FMap.supp_empty, SSA.RA.View.supp_zero, Val.supp_num, ne] at e

private theorem avail {ps : List Job} (hi : ∀ p ∈ ps, 9 < p.1) : Available (initial .zero frame) c ps := by
  intro p hp
  have h := hi p hp
  exact ⟨by omega, by change p.1 ≠ 8; omega, fresh (by omega)⟩

private theorem ok : Handoff.Compatible (SSA.RAV.erase frame) heap 8 := by
  refine ⟨?_, by dsimp only [heap, Alloc.Table.Valid, Alloc.Layout.fits]; simp,
    fun hx => (fresh (by decide)).2 (supp_erase_subset frame hx), by decide⟩
  intro x
  rw [frame, erase_wr, erase_empty]
  change (if x = 9 then some (value 42) else none) = (if x = 9 then some 42 else none).map value
  split <;> rfl

private theorem ns : Reserve (initial .zero frame) c jobs :=
  ⟨fresh (by decide), avail (by simp [jobs]), by decide⟩

theorem stale : ¬ Cur .zero frame := by
  intro h
  have seen := (h _ _ (wr_val_self ..)).2
  rw [Hist.lastTs_one] at seen
  simp at seen

theorem zero : Checked 42 [] frame heap (relay c 42 42 []) (Handoff.result heap) :=
  (checked_iff (b := 42) (ps := []) ok ⟨fresh (by decide), avail (by simp), by decide⟩ 42).2 ⟨rfl, rfl⟩

theorem three (v : Byte) (k : Alloc.Heap) :
    Checked 42 [255, 181, 7] frame heap (relay c 42 v jobs) k ↔ v = 7 ∧ k = Handoff.result heap :=
  checked_iff ok ns v

theorem clocks (w : Nat) :
    (∃ τ, Execution RAVLifetime.Step ((target 42 [255, 181, 7], Views.init .zero), frame)
      (binders trace) ((τ, (inc w).views), frame)) ↔ 4 ≤ w := by
  have h := raw_iff (b := 42) (z := inc w) ns.address ns.workers
  constructor
  · rintro ⟨τ, go⟩
    obtain ⟨k, gt, out⟩ := h.1 ⟨τ, go⟩
    have time := congrArg (fun z : Data => (z.view 0).ts 8) out
    change (SSA.RA.View.zero.set 8 w).ts 8 = (SSA.RA.View.zero.set 8 k.val).ts 8 at time
    simp at time
    change 3 < k.val at gt
    omega
  · intro gt
    exact h.2 ⟨⟨w, by omega⟩, gt, rfl⟩

theorem backing :
    (∃ q s, Execution (Offer 0) (entry 42 [255, 181, 7] frame heap) trace q ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial heap.bytes)) (trace.map Event.action) s ∧
      Handoff.result heap = q.ledger.heap (RA.finalMem s.bytes)) ∧
    (∃ q n, Execution (Offer 0) (entry 42 [255, 181, 7] frame heap) trace q ∧
      Execution Buffered (xembed heap.bytes) trace (xembed n) ∧ Handoff.result heap = q.ledger.heap n) :=
  let go := (three 7 _).2 ⟨rfl, rfl⟩
  ⟨(backing_iff ok.bytes).2 go, (drained_iff ok.bytes).2 go⟩

theorem retired : (Handoff.result heap).check c.ticket .read 1 = .error (.ub .stale) :=
  Alloc.dead_check _ _ _ _ (Handoff.retired ok.valid)

/-- Choose the cut after the second child's finish using a raw prefix
that ends at its store. The raw execution is not assumed to extend. -/
theorem finish_cut {τ : RAVLifetime.Pool (Val Nat)} {z : Data}
    (go : Execution RAVLifetime.Step ((target 42 [255, 181, 7], Views.init .zero), frame)
      (binders (trace.take 7)) ((τ, z.views), z.mem)) :
    ∃ q k, Coupled (entry 42 [255, 181, 7] frame heap) heap (target 42 [255, 181, 7])
      (initial .zero frame) (trace.take 8) q k τ z :=
  (prefix_iff_coupled (b := 42) ok ns (List.take_prefix 8 trace)).1 go

private def again : List Job := [(20, 1), (20, 2)]
private def labels : List (Finset Nat) := [{8}, {20}, ∅, ∅, {20}, ∅, ∅, ∅, ∅]

/-- Actual RAV steps and termination on a repeated ID. -/
theorem reuse_raw :
    ∃ τ, Execution RAVLifetime.Step ((target 0 [1, 2], Views.init .zero), frame)
      labels ((τ, (inc 3).views), frame) ∧ τ.Done (.num 2) := by
  have av : Available (initial .zero frame) c again := avail (by simp [again])
  obtain ⟨τ, go⟩ := (raw_iff (b := 0) (z := inc 3) (fresh (by decide)) av).2
    ⟨⟨3, by decide⟩, by decide, rfl⟩
  exact ⟨τ, go, (recover av go).2⟩

/-- No word, from any Sail cut or pool, can match those ordered labels. -/
theorem reuse_impossible {X : Type} [Nominal Nat X] {q r : Cut X} {es : List Event}
    (eq : binders es = labels) : ¬ Execution (Offer 0) q es r := by
  intro o
  have nd := distinct_of_binders (ps := again) (c := c) (b := 0) (v := 2) o eq
  simp [again] at nd

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay.Regression
