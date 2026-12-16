module

public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Fault
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Fifo

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs

open Silmaril.X86.MemoryModel.Tso Silmaril.SSA
open MemoryDialects (sc tso ra)

open Silmaril.Isotope.LambdaSSA.Semantics
open V2.X86 BlockBridge

private theorem stale : (MemoryDialects.raObs workers).feasible (fenced.map ssa) := by
  let x : MemoryDialects.History.Write Byte := ⟨0, 1, 0⟩
  let r := (MemoryDialects.History.initial workers).publish 0 x
  have wr : MemoryDialects.History.Step (MemoryDialects.History.initial workers) (.cell 0 0 (.write 1)) r :=
    .write x rfl rfl rfl (by simp [MemoryDialects.History.initial]) (by simp [MemoryDialects.History.initial])
  have f0 : MemoryDialects.History.Step r (.sync 0 .fence) r := .sync (c := r.base.control) rfl
  have f1 : MemoryDialects.History.Step r (.sync 1 .fence) r := .sync (c := r.base.control) rfl
  have rd : MemoryDialects.History.Step r (.cell 1 0 (.read 0)) r :=
    .read (src := none) rfl rfl (.initial (by simp [r, MemoryDialects.History.State.publish, MemoryDialects.History.initial]))
  exact ⟨r, .visible wr (.visible f0 (.visible f1 (.visible rd (.nil _))))⟩

theorem fence_gap : (∀ e ∈ fenced, ready workers e) ∧
    (MemoryDialects.raObs workers).feasible (fenced.map ssa) ∧
    ¬ ∃ s, Execution RA.Step (RA.initial workers.heap) (fenced.map sail) s := by
  refine ⟨?_, stale, ?_⟩
  · simp only [fenced, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, ⟨rfl, rfl, rfl⟩⟩
  rintro ⟨_, run⟩
  cases run with
  | cons wr tail =>
    cases tail with
    | cons f0 tail =>
      cases tail with
      | cons f1 tail =>
        cases tail with
        | cons rd _ =>
          obtain ⟨heap, seen⟩ := RA.store_latest wr (by intros; rfl)
          have data := RA.load_latest rd (by
            intro x hx
            have h := seen x hx
            cases f0; cases f1
            simp [RA.fence, RA.join]; omega)
          rw [(RA.fence_frame f1).2, (RA.fence_frame f0).2, heap] at data
          cases data

private theorem worker (t : Nat) (live : t < 2) :
    replay (writers t) t [.store t 0 [1]] .unit := by
  simp only [writers, live, ↓reduceIte]
  exact Tm.Eval.let₁ (.op (.pair .var .var)
    ((store_iff t 0 1 ..).mpr ⟨rfl, rfl⟩)) .var

private theorem eval_writes : evaluates writers (writes.map sail) (fun _ => .unit) := by
  rintro (_ | _ | t)
  · exact worker 0 (by decide)
  · exact worker 1 (by decide)
  · simp [writers, writes, sail, XEvent.thread, show ¬ t + 1 + 1 < 2 by omega]
    exact .var

theorem writers_fault :
    bad program writers .sc .writesOnly workers ∧
    RaceLadder.Fault .sc .writesOnly program writers workers.heap := by
  obtain ⟨q, ctrl, _⟩ := (schedule_iff ..).mpr eval_writes
  have ok : ∀ e ∈ writes, ready workers e := by
    simp only [writes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have h : bad program writers .sc .writesOnly workers := by
    refine ⟨writes.map ssa, ⟨writes, q, rfl, ctrl⟩, ?_, ?_⟩
    · exact ⟨_, sc_path (.cons (.store _ _ _ _) (.cons (.store _ _ _ _) (.nil _))) ok⟩
    · by_contra h
      have free := (MemoryDialects.raceFree_iff ..).mpr h
      cases free
  exact ⟨h, bad_fault h (by simp [reflects])⟩

theorem completion_gap :
    RaceLadder.Checked .sc .writesOnly program writers writers workers.heap [] (workers.put 0 42).heap ∧
    ¬ (MemoryDialects.scObs workers).completed .writes [] (workers.put 0 42) := by
  refine ⟨.inl writers_fault.2, ?_⟩
  rw [MemoryDialects.Observations.completed_of_safe ((MemoryDialects.raceFree_iff ..).mp rfl)]
  intro h
  have run := sc_recover (es := []) h
  generalize he : (workers.put 0 42).heap = m at run
  cases run
  have eq := congrFun he 0
  simp [MemoryDialects.World.put, workers, Litmus.zeroMem] at eq

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs
