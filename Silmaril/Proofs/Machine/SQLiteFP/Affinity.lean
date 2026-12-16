module

public import Silmaril.Machine.SQLiteFP.Affinity.Defs
import Silmaril.Machine.SQLiteFP.Thms

public section
namespace Silmaril.Proofs.Machine.SQLiteFP.Affinity
open Silmaril.Machine.MachineIR
open Silmaril.Machine.SQLiteFP
open Silmaril.Machine.SQLiteFP.Affinity
open Silmaril.X86 (Word)
open Silmaril.X86.Float hiding State Result

theorem load_valid : validate loadRow.bytes loadRow.op = true := by decide +kernel
theorem compare_valid : validate compareRow.bytes compareRow.op = true := by decide +kernel

private theorem load_summary : summarize? loadRow.op =
    some ⟨8, .lane .double (.pc 0xdf08c) (.zeroUpper .xmm1)⟩ := by decide +kernel

private theorem compare_summary : summarize? compareRow.op =
    some ⟨4, .lane .double (.operand (.reg .xmm0)) (.flags .xmm1 true)⟩ := by decide +kernel

private theorem fetch_eq {s t : State} (rip : s.cpu.core.rip = t.cpu.core.rip)
    (mem : s.memory = t.memory) : fetch s = fetch t := by
  unfold fetch; rw [rip, mem]

theorem run_add_two (bias : Word) (s : State) (code : Code) (k : Nat) {i j : Source}
    (pc : s.cpu.core.rip = bias + 0x11c0c)
    (hl : code (bias + 0x11c0c) = some loadRow)
    (hc : code (bias + 0x11c14) = some compareRow)
    (fl : fetch s = .ok (i, loadRow.bytes))
    (fc : fetch (({} : Delta).apply 8 s) = .ok (j, compareRow.bytes)) :
    run (checkedStep code) (k + 2) s =
      resume 12 s (run (checkedStep code) k) (testBound bias s) := by
  have addr : s.cpu.core.rip + 0xdf08c = bias + 0xf0c98 := by
    rw [pc, BitVec.add_assoc]; rfl
  rw [show k + 2 = (k + 1) + 1 from rfl,
    run_succ (s := s) (code := code) (by rw [pc, hl]) fl load_valid load_summary (k + 1)]
  simp only [Formula.delta, LaneArg.read, addr, testBound]
  cases loadLane .double s.memory (bias + 0xf0c98).toNat with
  | none => rfl
  | some b =>
    let d : Delta := { xmm := some (.xmm1, zeroLane .double b) }
    let t := d.apply 8 s
    have next : t.cpu.core.rip = bias + 0x11c14 := by
      rw [show t.cpu.core.rip = s.cpu.core.rip + 8 from rfl, pc, BitVec.add_assoc]; rfl
    have fetched : fetch t = .ok (j, compareRow.bytes) :=
      (fetch_eq (s := t) (t := ({} : Delta).apply 8 s) rfl rfl).trans fc
    simp only [reading, LaneUse.delta, resume]
    change run (checkedStep code) (k + 1) t = _
    rw [run_succ (s := t) (code := code) (by rw [next, hc]) fetched compare_valid compare_summary k]
    simp only [Formula.delta, LaneArg.read, readLane, reading, LaneUse.delta, t, d,
      Delta.readX, Delta.apply_mxcsr, Option.getD_none, reduceCtorEq, ↓reduceIte, lane_zeroLane,
      guarded]
    by_cases trap : s.cpu.mxcsr.faults
        (Scalar.compareDetected s.cpu.mxcsr .double true b (lane .double (s.cpu.readX .xmm0))) = true <;>
      simp only [trap, Bool.false_eq_true, ↓reduceIte, resume]
    simp only [Delta.apply, Option.getD_none, Option.getD_some, BitVec.add_assoc]
    rfl

end Silmaril.Proofs.Machine.SQLiteFP.Affinity
