module

public import Silmaril.Machine.MachineIR.Plan.Scalar.Defs
public import Silmaril.Machine.MachineIR.Rewrite.Thms
import Silmaril.Proofs.Machine.MachineIR.Plan.Scalar.Sound

/-! Exact rewrite rules for single primitives, lists and checked control flow. -/

public section
namespace Silmaril.Machine.MachineIR.Plan.Scalar
open MachineIR
open X86.Float (MXCSR Detected Precision lane)

/-- No assumption on the scalar inputs, memory, exception masks or primitive length. -/
theorem eval_scalar (i : X86.Float.Instr) (n : Nat) (s : State) :
    (Op.prim (.scalar i) n).eval s = (scalar i).eval s :=
  Proofs.Machine.MachineIR.Plan.Scalar.eval_scalar i n s

theorem eval_relative (i : ScalarRead) (n : Nat) (s : State) :
    (Op.prim (.relative i) n).eval s = (relative i).eval s :=
  Proofs.Machine.MachineIR.Plan.Scalar.eval_relative i n s

theorem summarize?_sound {op : Op} {p : Summary} (h : summarize? op = some p) (s : State) :
    op.eval s = p.eval s :=
  Proofs.Machine.MachineIR.Plan.Scalar.summarize?_sound h s

/-- Compute a first-order summary with its all-input proof. -/
@[expose] def certify? (op : Op) : Option {p : Summary // ∀ s, op.eval s = p.eval s} :=
  match h : summarize? op with
  | none => none
  | some p => some ⟨p, summarize?_sound h⟩

/-- The premise required by MachineIR's backend selector. -/
theorem backend_sound (op : Op) (f : State → Result) (h : backend op = some f) : f = op.eval := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  exact funext fun s => (summarize?_sound hp s).symm

/-- Includes refusals and stops, with fallback to the original semantics
for all other operations. -/
theorem step_eq (t : Table) : Rewrite.step [backend] t = checkedStep (lookup t) := by
  apply Rewrite.step_eq
  simpa only [List.mem_singleton, forall_eq] using backend_sound

/-- A supplied sequence of typed operations. This alone makes no claim
about instruction fetch or reachability of the sequence. -/
theorem foldlM_eval {ops : List Op} {ps : List Summary} (h : ops.mapM summarize? = some ps)
    (s : State) :
    ops.foldlM (fun t op => op.eval t) s = ps.foldlM (fun t p => p.eval t) s :=
  Proofs.Machine.MachineIR.Plan.Scalar.foldlM_eval h s

theorem checkedStep_eq {code : Code} {s : State} {row : Row} {src : Source} {p : Summary}
    (atPC : code s.cpu.core.rip = some row) (hf : fetch s = .ok (src, row.bytes))
    (valid : validate row.bytes row.op = true) (hp : summarize? row.op = some p) :
    checkedStep code s = .ok (p.eval s) := by
  simp only [checkedStep, checkedWith, atPC, hf, ne_eq, not_true_eq_false, ↓reduceIte, valid,
    summarize?_sound hp]

/-- Continue an arbitrary mixed program only on retirement. The next step
rechecks executable memory, including after stores. -/
theorem run_succ {code : Code} {s : State} {row : Row} {src : Source} {p : Summary}
    (atPC : code s.cpu.core.rip = some row) (hf : fetch s = .ok (src, row.bytes))
    (valid : validate row.bytes row.op = true) (hp : summarize? row.op = some p) (k : Nat) :
    run (checkedStep code) (k + 1) s =
      resume p.size s (run (checkedStep code) k) (p.rhs.delta s) := by
  rw [run, checkedStep_eq atPC hf valid hp, Summary.eval]
  cases p.rhs.delta s <;> rfl

theorem guarded_masked {m : MXCSR} (masked : m.AllMasked) (e : Detected) (d : Delta) :
    guarded m e d = .ok { d with mxcsr := some (m.record e.all) } := by
  simp [guarded, MXCSR.faults, MXCSR.unmasked_eq_false_of_allMasked masked]

theorem guarded_fault {m : MXCSR} {e : Detected} (h : m.faults e = true) (d : Delta) :
    guarded m e d = .error (.simd (m.faultRecord e)) := by
  simp [guarded, h]

/-- Forward the value of a retired MOVSS/MOVSD store into a subsequent
same-width read of the same operand. Write permission need not imply read permission. -/
theorem read_after_store {s : State} {d : Delta} {p : Precision} {a : X86.Mem} {src : X86.XReg}
    (h : (Formula.store p a src).delta s = .ok d) (n : Nat) :
    (LaneArg.operand (.mem a)).read p (d.apply n s) =
      if s.memory.checkSpan .read (a.addr s.cpu) p.bytes then some (lane p (s.cpu.readX src))
      else none :=
  Proofs.Machine.MachineIR.Plan.Scalar.read_after_store h n

namespace Delta
variable (d : Delta) (n : Nat) (s : State)

@[simp] theorem rip : (d.apply n s).cpu.core.rip = s.cpu.core.rip + BitVec.ofNat 64 n := rfl
@[simp] theorem fsBase : (d.apply n s).cpu.core.fsBase = s.cpu.core.fsBase := rfl
@[simp] theorem apply_flags : (d.apply n s).cpu.core.flags = d.flags.getD s.cpu.core.flags := rfl
@[simp] theorem apply_mxcsr : (d.apply n s).cpu.mxcsr = d.mxcsr.getD s.cpu.mxcsr := rfl
@[simp] theorem apply_memory : (d.apply n s).memory = d.memory.getD s.memory := rfl

@[simp] theorem readX (q : X86.XReg) :
    (d.apply n s).cpu.readX q =
      match d.xmm with
      | none => s.cpu.readX q
      | some (r, v) => if q = r then v else s.cpu.readX q := by
  simp only [Delta.apply, X86.Float.State.readX]
  cases d.xmm <;> rfl

@[simp] theorem read (q : X86.Reg) :
    (d.apply n s).cpu.core.read q =
      match d.gpr with
      | none => s.cpu.core.read q
      | some (r, v) => if q = r then v else s.cpu.core.read q := by
  simp only [Delta.apply, X86.State.read]
  cases d.gpr <;> rfl

end Delta
end Silmaril.Machine.MachineIR.Plan.Scalar
