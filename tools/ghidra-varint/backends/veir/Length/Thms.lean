module

public import Length.Defs
public import Length.Emitted
import Length.Proofs.Function
import Silmaril.Machine.Ghidra.Backends.Thms

/-! The sole target condition identifies the typed, parsed graph.
No execution facts or entry validity are required of the caller. -/

public section
namespace GhidraReplay.Length
open Veir Silmaril.Machine.Ghidra Varint
variable {ctx : WfIRContext OpCode} {fn : OperationPtr}

/-- The PC association covers the raw snapshot in order, without aliases. -/
theorem layout : pcs = code.map Instr.pc ∧ (pcs.map (fun pc => (label pc).id)).Nodup ∧
    (pcs.map (fun pc => (packet pc).rows.length)).sum = 186 := by
  exact ⟨rfl, by decide, rfl⟩

/-- Every certified PC names a block in the same context. -/
theorem valid (shape : inspect ctx.raw fn = emitted) {pc} (atPC : pc ∈ pcs) :
    (label pc).InBounds ctx.raw :=
  Proofs.valid (shape.trans emitted_exact) atPC

/-- Both actual steps exist. They agree on the successor or return, all
seven register values and memory, and preserve register bounds. -/
theorem step (shape : inspect ctx.raw fn = emitted) (pc : Nat) (r : Regs)
    (s : InterpreterState ctx) (atPC : pc ∈ pcs) (hr : Backends.fits r) :
    ∃ i f t, code.find? (·.pc == pc) = some i ∧ i.step r = .ok f ∧ safe f ∧
      t.memory = s.memory ∧
      interpretBlock (label pc) (encode r) s (valid shape atPC) = .ok (t, action f) :=
  Proofs.step (shape.trans emitted_exact) pc r s ⟨atPC, hr⟩

/-- Discharge the premise of `GhidraReplay.length_of_blocks`. -/
theorem blocks_agree (shape : inspect ctx.raw fn = emitted) :
    BlocksAgree (ctx := ctx) code label invariant :=
  Proofs.blocks (shape.trans emitted_exact)

/-- All starting PCs, all fuel and all representable scratch registers.
Exhaustion yields exactly the completed raw prefix. -/
theorem trace_eq (shape : inspect ctx.raw fn = emitted) (fuel pc : Nat) (r : Regs)
    (s : InterpreterState ctx) (atPC : pc ∈ pcs) (hr : Backends.fits r) (pre : Trace) :
    Matches s.memory pre (Backends.source code fuel pc r)
      (run fuel (label pc) (encode r) s (valid shape atPC) pre) :=
  Proofs.trace (shape.trans emitted_exact) fuel pc r s ⟨atPC, hr⟩ pre

/-- The same observations hold against the shared, lowered Silmaril CFG. -/
theorem cfg_trace_eq (shape : inspect ctx.raw fn = emitted) (fuel pc : Nat) (r : Regs)
    (s : InterpreterState ctx) (atPC : pc ∈ pcs) (hr : Backends.fits r) (pre : Trace) :
    Matches s.memory pre (Backends.interpret Backends.lengthCFG fuel pc r)
      (run fuel (label pc) (encode r) s (valid shape atPC) pre) := by
  rw [Backends.trace_eq code _ Backends.lower_length fuel pc r hr]
  exact trace_eq shape fuel pc r s atPC hr pre

/-- At entry, 32 block steps suffice, including the return. Bounded
replay and the upstream CFG interpreter produce the same final state. -/
theorem finished (shape : inspect ctx.raw fn = emitted) (r : Regs) (hr : Backends.fits r)
    (s : InterpreterState ctx) (fuel : Nat) (enough : budget ≤ fuel) :
    let p := label 0
    let h := valid shape (pc := 0) (by decide)
    ∃ final t, execute code fuel 0 r = .ok final ∧
      run fuel p (encode r) s h =
        .ok (encodedTrace (Backends.source code fuel 0 r).trace, some (t, encode final)) ∧
      interpretBlockCFG p (encode r) s h = .ok (t, encode final) ∧
      t.memory = s.memory ∧ final.rdi = 0 ∧ final.rax = groups 10 r.rdi :=
  Proofs.finished (shape.trans emitted_exact) r hr s fuel enough

/-- The verified top-level operation is a function with a single body. -/
theorem header (shape : inspect ctx.raw fn = emitted) :
    fn.InBounds ctx.raw ∧ fn.isFunctionLike ctx.raw ∧ fn.getNumRegions! ctx.raw = 1 :=
  Proofs.header (shape.trans emitted_exact)

/-- Enter through the actual function and region. Memory is arbitrary. -/
theorem function_eq (shape : inspect ctx.raw fn = emitted) (r : Regs) (hr : Backends.fits r)
    (mem : MemoryState) :
    let f := FunctionOp.of fn ctx.raw (header shape).2.1
    ∃ q, execute code budget 0 r = .ok q ∧
      interpretFunction f (encode r) mem (header shape).1 = .ok (mem, encode q) ∧
      q.rdi = 0 ∧ q.rax = groups 10 r.rdi :=
  Proofs.function (shape.trans emitted_exact) r hr mem

/-- Every UInt64 input returns the specified count as a non-poison i64
in slot 1 (RAX). `Varint.group_count` characterizes the least positive count. -/
theorem length_eq (shape : inspect ctx.raw fn = emitted) (x : UInt64) (mem : MemoryState) :
    let r : Regs := { rdi := x.toNat }
    let f := FunctionOp.of fn ctx.raw (header shape).2.1
    ∃ q, execute code budget 0 r = .ok q ∧
      interpretFunction f (encode r) mem (header shape).1 = .ok (mem, encode q) ∧
      (encode q)[1]? = some (.int 64 (.val (measured x).toBitVec)) :=
  Proofs.count (shape.trans emitted_exact) x mem

end GhidraReplay.Length
