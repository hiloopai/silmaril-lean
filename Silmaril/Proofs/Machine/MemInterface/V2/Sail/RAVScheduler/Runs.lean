module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Paths

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

variable {q : Nat → RawState X} {k : Nat → Tick} {m : Nat → Mem}
  {b : RaceLadder.Model} {p : Policy}

/-- Exact correspondence over a fixed sequence of raw control states, ticks and byte cuts. -/
theorem stream_iff (inv : Invariant root lock (q 0)) (init : Aligned root lock (q 0) (m 0) c)
    (ok : ∀ n, Allowed lock c.mem.dom (k n)) :
    Checked b p root (fun n => annotate lock (q n)) k m ↔ Lifted root lock c q k m := by
  rw [InfiniteScheduler.checked_iff]
  constructor
  · rintro ⟨ctl, sc⟩
    have go := (annotate_path inv).mpr ctl
    let I := fun n (r : Config X) =>
      Invariant root lock (q n) ∧ Aligned root lock (q n) (m n) r ∧ r.mem.dom = c.mem.dom
    have grow (n) (r : Config X) (h : I n r) :
        ∃ d, I (n + 1) d ∧ Turn root r (k n) d := by
      obtain ⟨d, turn, match', dom⟩ := lift_turn h.1 h.2.1 (go n) (by rw [h.2.2]; exact ok n) (sc n)
      exact ⟨d, ⟨(annotate_step h.1 (go n)).1, match', dom.trans h.2.2⟩, turn⟩
    obtain ⟨r, start, hold, turns⟩ := chain (I := I) (R := fun n x y => Turn root x (k n) y)
      (s := c) ⟨inv, init, rfl⟩ grow
    exact ⟨go, r, start, fun n => (hold n).2.1, turns⟩
  · rintro ⟨go, r, _, h, turns⟩
    exact ⟨(annotate_path inv).mp go, fun n => erase_turn (turns n) (h n).bytes (h (n + 1)).bytes⟩

/-- Existentially hide the projected stream to compare uninstrumented weak executions. -/
theorem raw_stream_iff (inv : Invariant root lock (q 0)) (init : Aligned root lock (q 0) u c)
    (ok : ∀ n, Allowed lock c.mem.dom (k n)) :
    RawRuns b root q k u ↔ ∃ m, m 0 = u ∧ Lifted root lock c q k m := by
  rw [raw_iff inv]
  apply exists_congr
  intro m
  apply and_congr_right
  intro eq
  exact (InfiniteScheduler.checked_iff (b := b) (p := .conflict)).symm.trans
    (stream_iff inv (eq.symm ▸ init) ok)

/-- Every tick is a genuine step, so no fairness or stutter argument is needed. -/
theorem divergence (h : Lifted root lock c q k m) :
    SSA.RAV.RPoolDiverges (SSA.RAV.mach Nat) c.control c.mem := by
  obtain ⟨_, r, rfl, _, go⟩ := h
  refine ⟨fun s w => ∃ n, s = (r n).control ∧ w = (r n).mem, ⟨0, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨n, rfl, rfl⟩
  exact .inr ⟨∅, _, _, turn_step (go n), n + 1, rfl, rfl⟩

variable {x y : RawState X} {ts : List Tick}

theorem endpoints (h : Path root lock x u c ts y v d) :
    Aligned root lock x u c ∧ Aligned root lock y v d ∧
      SSA.RAV.RPoolReaches (SSA.RAV.mach Nat) c.control c.mem d.control d.mem := by
  induction h with
  | nil h => exact ⟨h, h, .refl ..⟩
  | cons h _ step _ ih => exact ⟨h, ih.2.1, .step (turn_step step) ih.2.2⟩

private theorem project (h : Path root lock x u c ts y v d) :
    Execution Protocol.step u (Visible.events ts) v := by
  induction h with
  | nil => exact .nil _
  | cons h _ st more ih =>
    have sc := erase_turn st h.bytes (endpoints more).1.bytes
    cases st <;> exact .cons sc ih

/-- Both online monitors, including the drained finite TSO semantics, at fixed raw ticks. -/
theorem finite_iff (inv : Invariant root lock x) (init : Aligned root lock x u c)
    (ctrl : (Protocol.schedule (raw root)).MTr x ts y) (ok : ∀ t ∈ ts, Allowed lock c.mem.dom t) :
    MixedScheduler.Checked b p root (annotate lock x) (annotate lock y) u (Visible.events ts) v ↔
      ∃ d, Path root lock x u c ts y v d := by
  rw [MixedScheduler.checked_iff]
  constructor
  · rintro ⟨sched, sc⟩
    clear sched
    induction ctrl generalizing c u with
    | refl => cases sc; exact ⟨c, .nil init⟩
    | @stepL s z t zs f st _ ih =>
      have here := ok z (.head _)
      cases z with
      | env | silent => exact here.elim
      | effect i a =>
        cases sc with
        | cons act tail =>
          obtain ⟨d, go, hd, dom⟩ := lift_turn inv init st here act
          obtain ⟨e, path⟩ := ih (annotate_step inv st).1 hd
            (by rw [dom]; exact fun t ht => ok t (.tail _ ht)) tail
          exact ⟨e, .cons init st go path⟩
  · rintro ⟨d, path⟩
    exact ⟨(annotate_prefix inv ⟨ts, ctrl, rfl⟩).2, project path⟩

/-- In particular, any reflected prefix or exit runs on all three Sail bases. -/
theorem path_checked (inv : Invariant root lock x) (path : Path root lock x u c ts y v d) :
    MixedScheduler.Checked b p root (annotate lock x) (annotate lock y) u (Visible.events ts) v := by
  have ctrl : (Protocol.schedule (raw root)).MTr x ts y := by
    clear inv
    induction path with
    | nil => exact .refl
    | cons _ go _ _ ih => exact .stepL go ih
  exact MixedScheduler.checked_iff.mpr ⟨(annotate_prefix inv ⟨ts, ctrl, rfl⟩).2, project path⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
