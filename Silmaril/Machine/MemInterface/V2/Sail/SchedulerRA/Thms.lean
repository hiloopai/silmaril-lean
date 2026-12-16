module

public import Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.SchedulerRA.Access
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.SchedulerRA.Scheduler
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.SchedulerRA.Example

/-! # Sail data executions in Neel Krishnaswami's concurrent SSA

See the [contract](../SchedulerRA.md) for source correspondence and limits.
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA

open Silmaril.X86.MemoryModel.Tso
open SSA.RAModelBridge (Scheduler)
open scoped Pointwise

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {c d : SSA.RAModelBridge.Config Nat X}
  {e : XEvent Nat} {es : List (XEvent Nat)} {σ τ : Scheduler Nat X} {s' : RA.State Nat}
  {w g : SSA.Heap Nat} {u v : Mem} {b : RaceLadder.Model} {Q : Set (X × SSA.Heap Nat)}

/-- Every labelled data turn is a genuine SSA scheduler step with no new names. -/
theorem turn_step (h : turn root c e d) : SSA.RAModelBridge.Step root c ∅ d :=
  Proofs.turn_step h

/-- Forgetting the word yields a run of the source RA scheduler. -/
theorem erase (h : Execution (turn root) c es d) : SSA.RAModelBridge.Run root c ∅ d :=
  Proofs.erase h

/-- The RA simulation does not require typing. Certification also yields SC replay. -/
theorem execution (ctrl : Execution (Issue root) c.pool es τ)
    (mem : Execution RA.Step (RA.initial u) es s')
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (ok : (∀ e ∈ es, mapped w e) ∨ ¬ SSA.RAModelBridge.Faults root c) :
    ∃ d, Execution (turn root) c es d ∧ d.pool = τ ∧ agrees (RA.finalMem s') d.mem.heap ∧
      (SSA.RAModelBridge.Certified root c → Execution SCStep u es (RA.finalMem s')) :=
  Proofs.execution ctrl mem init eq ok

/-- The typed Sail control graph follows the actual pending trees and their continuations. -/
theorem schedule (ctrl : Visible.Runs (program root).schedule σ es τ) :
    Execution (Issue root) σ es τ :=
  Proofs.schedule ctrl

/-- Simulate any of the three finite Sail base runs, including the exact final heap. -/
theorem runs (h : RaceLadder.Runs b (program root) c.pool τ u es v)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (ok : (∀ e ∈ es, mapped w e) ∨ ¬ SSA.RAModelBridge.Faults root c) :
    ∃ d, Execution (turn root) c es d ∧ SSA.RAModelBridge.Run root c ∅ d ∧ d.pool = τ ∧ agrees v d.mem.heap ∧
      (SSA.RAModelBridge.Certified root c → RaceLadder.Runs .sc (program root) c.pool τ u es v) :=
  Proofs.runs h init eq ok

/-- A source correctness certificate suffices for SC replay, without any separate
address or race-detector condition. -/
theorem correct_iff (correct : SSA.RAModelBridge.Correct root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w) :
    RaceLadder.Runs b (program root) c.pool τ u es v ↔
      RaceLadder.Runs .sc (program root) c.pool τ u es v :=
  Proofs.correct_iff correct init eq

/-- A reachable Sail race overrides the correctness guarantee for the checked model.
Excluding such faults suffices, for either policy. -/
theorem checked_iff {p : RaceUB.Policy} (correct : SSA.RAModelBridge.Correct root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (safe : ¬ RaceLadder.Fault b p (program root) c.pool u) :
    RaceLadder.Checked b p (program root) c.pool τ u es v ↔
      RaceLadder.Runs .sc (program root) c.pool τ u es v :=
  (RaceLadder.checked_iff_of_no_fault safe).trans (correct_iff correct init eq)

/-- On termination, retain the upstream nominal and framed postcondition. -/
theorem exit_post {x : X} (correct : SSA.RAModelBridge.Correct root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (h : RaceLadder.Runs b (program root) c.pool τ u es v) (done : τ.Done x) :
    ∃ d, SSA.RAModelBridge.Exits root c ∅ x d ∧ d.pool = τ ∧ agrees v d.mem.heap ∧
      ∃ (B : Finset Nat) (y : X) (h' w' : SSA.Heap Nat), SSA.Nom.Res.mk ∅ (x, d.mem.heap) = SSA.Nom.Res.mk B (y, w') ∧
        Disjoint B (SSA.Nom.supp g) ∧ SSA.Avoids B Q ∧ SSA.SepAlg.Join h' g w' ∧ (y, h') ∈ Q :=
  Proofs.exit_post correct init eq h done

/-- Source totality supplies a completion in the full SSA scheduler after the prefix. -/
theorem completion (total : SSA.RAModelBridge.Total root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (h : RaceLadder.Runs b (program root) c.pool τ u es v) :
    ∃ d, SSA.RAModelBridge.Run root c ∅ d ∧ d.pool = τ ∧ agrees v d.mem.heap ∧
      ¬ (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap ∧ ∃ B x f, SSA.RAModelBridge.Exits root d B x f :=
  Proofs.completion total init eq h

/-- Every addressable data schedule can issue typed Sail requests. -/
theorem realize (ctrl : Execution (Issue root) σ es τ) (ok : ∀ e ∈ es, addressable e) :
    Visible.Runs (program root).schedule σ es τ :=
  Proofs.realize ctrl ok

/-- The corresponding source outcome is present and has the same heap. -/
theorem exit_out {x : X} (correct : SSA.RAModelBridge.Correct root c g Q)
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (h : RaceLadder.Runs b (program root) c.pool τ u es v) (done : τ.Done x) :
    ∃ out heap, SSA.RAModelBridge.out root c = some out ∧ agrees v heap ∧
      some (SSA.Nom.Res.mk ∅ (x, heap)) ∈ out :=
  Proofs.exit_out correct init eq h done

/-- A typed Sail read executes an actual open SSA region and returns the byte as a number. -/
theorem read_exits (root : Nat) (a : BitVec 64) (b : Byte) :
    let u := single a.toNat b
    let c := SSA.RAModelBridge.start root (readRegion.den (PUnit.unit, a.toNat)) (SSA.Heap.single a.toNat (value b))
    ∃ d, RA.Runs (program root) c.pool d.pool u [.load root a.toNat [b]] u ∧
      SSA.RAModelBridge.Exits root c ∅ (value b) d ∧ agrees u d.mem.heap :=
  Proofs.read_exits root a b

end Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA
