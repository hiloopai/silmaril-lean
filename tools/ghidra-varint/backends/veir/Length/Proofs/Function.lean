module

public import Length.Proofs.Correctness
import all Veir.Interpreter.Basic
import all Veir.Interfaces.FunctionInterfaces
import all Veir.GlobalOpInfo
import all Veir.Dialects.Func.OpInfo

namespace GhidraReplay.Length.Proofs
open Veir Silmaril.Machine.Ghidra Varint
variable {ctx : WfIRContext OpCode} {fn : OperationPtr}

public theorem header (c : inspect ctx.raw fn = expected) :
    fn.InBounds ctx.raw ∧ fn.isFunctionLike ctx.raw ∧ fn.getNumRegions! ctx.raw = 1 := by
  have op := congrArg Image.fn c
  simp only [inspect, expected, readOp] at op
  split at op
  · rename_i ok
    have kind := congrArg (fun o : OpView => o.kind.1) (Option.some.inj op)
    have reg := congrArg OpView.regions (Option.some.inj op)
    change fn.getOpType! ctx.raw = .func .func at kind
    refine ⟨ok, ?_, reg⟩
    rw [OperationPtr.isFunctionLike, kind]
    rfl
  · cases op

public theorem function (c : inspect ctx.raw fn = expected) (r : Regs) (hr : Backends.fits r)
    (mem : MemoryState) :
    let f := FunctionOp.of fn ctx.raw (header c).2.1
    ∃ q, execute code budget 0 r = .ok q ∧
      interpretFunction f (encode r) mem (header c).1 = .ok (mem, encode q) ∧
      q.rdi = 0 ∧ q.rax = groups 10 r.rdi := by
  obtain ⟨ok, likeFn, one⟩ := header c
  let f := FunctionOp.of fn ctx.raw likeFn
  have n : fn.getNumRegions ctx.raw ok = 1 := by
    rw [← OperationPtr.getNumRegions!_eq_getNumRegions ok, one]
  let region := f.getFunctionBody ok (by omega)
  have hb : region.InBounds ctx.raw := by grind
  have entry := congrArg Image.entry c
  have body : fn.getRegion! ctx.raw 0 = region := by
    exact OperationPtr.getRegion!_eq_getRegion (hin := ok) (by omega)
  simp only [inspect, expected, ok, one, and_self, ↓reduceIte, Option.bind_some, body, hb,
    RegionPtr.getFirstBlock!_eq_getFirstBlock hb] at entry
  let s : InterpreterState ctx := ⟨.empty ctx, mem⟩
  obtain ⟨q, t, raw, _, cfg, hm, rdi, rax⟩ := finished c r hr s budget (Nat.le_refl _)
  have reg : interpretRegion region (encode r) s hb = .ok (t, encode q) := by
    rw [interpretRegion]
    split <;> grind
  refine ⟨q, raw, ?_, rdi, rax⟩
  rw [interpretFunction, dite_eq_right (by simp [n])]
  change (interpretRegion region (encode r) s hb >>= _) = _
  rw [reg]
  change Interp.ok (t.memory, encode q) = _
  rw [hm]

public theorem count (c : inspect ctx.raw fn = expected) (x : UInt64) (mem : MemoryState) :
    let r : Regs := { rdi := x.toNat }
    let f := FunctionOp.of fn ctx.raw (header c).2.1
    ∃ q, execute code budget 0 r = .ok q ∧
      interpretFunction f (encode r) mem (header c).1 = .ok (mem, encode q) ∧
      (encode q)[1]? = some (.int 64 (.val (measured x).toBitVec)) := by
  let r : Regs := { rdi := x.toNat }
  have hr : Backends.fits r := ⟨x.toNat_lt, by simp [r, modulus]⟩
  obtain ⟨q, src, tgt, _, count⟩ := function c r hr mem
  refine ⟨q, src, tgt, ?_⟩
  change some (RuntimeValue.int 64 (.val (BitVec.ofNat 64 q.rax))) = _
  rw [count]
  rfl

end GhidraReplay.Length.Proofs
