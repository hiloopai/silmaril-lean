module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Streams
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Entry

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

variable {b : RaceLadder.Model} {u : Mem} {lock : Nat} {s : Nat → RawState X}
theorem project (ctl : ControlPath root q k) :
    Feasible b u k ↔ ∃ m, m 0 = u ∧ Runs b root q k m := by
  constructor
  · cases b <;> rintro ⟨s, hs, h⟩
    · exact ⟨s, hs, ctl, h⟩
    case ra =>
      let m n := RA.finalMem (s n).bytes
      have eq : m 0 = u := by unfold m; rw [hs]; rfl
      exact ⟨m, eq, ctl, s, by rw [eq]; exact hs, h, fun _ => rfl⟩
    case tso =>
      let m n := MixedScheduler.overlay (q n).1.2 (s n)
      have eq : m 0 = u := by
        unfold m; rw [hs]; funext x
        unfold MixedScheduler.overlay; split <;> rfl
      exact ⟨m, eq, ctl, s, by rw [eq]; exact hs, h, fun _ => rfl⟩
  · rintro ⟨m, rfl, _, h⟩
    cases b with
    | sc => exact ⟨m, rfl, h⟩
    | ra | tso => obtain ⟨s, hs, go, _⟩ := h; exact ⟨s, hs, go⟩

theorem raw_iff (inv : Invariant root lock (s 0)) :
    RawRuns b root s k u ↔ ∃ m, m 0 = u ∧ Runs .sc root (fun n => annotate lock (s n)) k m := by
  constructor
  · rintro ⟨ctrl, exec⟩
    obtain ⟨m, eq, h⟩ := (project ((annotate_path inv).mp ctrl)).mp exec
    exact ⟨m, eq, to_sc h⟩
  · rintro ⟨m, eq, h⟩
    exact ⟨(annotate_path inv).mpr h.1, (project h.1).mpr ⟨m, eq, runs_iff.mpr h⟩⟩

theorem prog2_no_infinite {a : Nat} (ne : a ≠ 0) {s : Nat → RawState (SSA.Val Nat)}
    (init : (s 0).1 = MixedScheduler.site (allocated a)) :
    ¬ RawRuns b 0 s k (SchedulerRA.single a 0) := by
  rintro ⟨path, exec⟩
  obtain ⟨l, ctl⟩ := prog2_path init path
  obtain ⟨_, eq, run⟩ := (project ctl).mp exec
  exact prog2_finite ne init eq path (to_sc run).2

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
