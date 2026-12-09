module

public import CodecRunner
import all Veir.Interpreter.Basic
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

public section

namespace GhidraReplay.Codec
open Veir

/-- Every return within both bounds agrees with VeIR's CFG interpreter,
including its entire memory. This includes diagnostic returns. -/
theorem run_sound {ctx : WfIRContext OpCode} (marker : BlockPtr → Bool) (ticks fuel : Nat)
    (block : BlockPtr) (args : Array RuntimeValue) (s : InterpreterState ctx)
    (h : block.InBounds ctx.raw) (hist out : History) (result : InterpreterState ctx × Array RuntimeValue)
    (success : run marker ticks fuel block args s h hist = .ok (out, some result)) :
    interpretBlockCFG block args s h = .ok result := by
  induction ticks generalizing fuel block args s hist with
  | zero => simp [run] at success
  | succ n ih =>
    rw [interpretBlockCFG]
    rw [run] at success
    by_cases stop : (marker block && fuel == 0) = true
    · simp [stop] at success
    simp only [stop, Bool.false_eq_true, ↓reduceIte] at success
    cases he : interpretBlock block args s h with
    | fail op => simp [he] at success
    | ub op => simp [he] at success
    | ok p =>
      obtain ⟨s', action⟩ := p
      cases action with
      | «return» res => simp_all
      | branch res next =>
        by_cases hb : next.InBounds ctx.raw
        · simp only [he, dite_eq_left hb] at success ⊢
          exact ih _ next res s' hb _ success
        · simp [he, hb] at success

/-- Starting at the first block of a one-region function with fresh SSA variables
produces the same memory and returned values as VeIR function interpretation. -/
theorem run_function_sound {ctx : WfIRContext OpCode} {op : OperationPtr}
    (fn : FunctionOp ctx.raw op) (ho : op.InBounds ctx.raw)
    (one : op.getNumRegions ctx.raw ho = 1)
    (entry : BlockPtr) (he : entry.InBounds ctx.raw)
    (first : fn.getFunctionBody!.getFirstBlock! ctx.raw = some entry)
    (marker : BlockPtr → Bool) (ticks fuel : Nat) (args : Array RuntimeValue) (mem : MemoryState)
    (out : History) (s' : InterpreterState ctx) (vals : Array RuntimeValue)
    (success : run marker ticks fuel entry args ⟨.empty ctx, mem⟩ he = .ok (out, some (s', vals))) :
    interpretFunction fn args mem ho = .ok (s'.memory, vals) := by
  have hrun := run_sound marker ticks fuel entry args ⟨.empty ctx, mem⟩ he #[] out _ success
  simp [interpretFunction, one, interpretRegion]
  split <;> grind

@[expose] def visits (marker : BlockPtr → Bool) (hist : History) : Nat :=
  hist.toList.countP (fun frame => marker frame.1)

/-- Exhaustion records exactly the charged marker entries and one final
marker where execution stops before interpreting the block. -/
theorem run_exhausted {ctx : WfIRContext OpCode} (marker : BlockPtr → Bool) (ticks fuel : Nat)
    (block : BlockPtr) (args : Array RuntimeValue) (s : InterpreterState ctx)
    (h : block.InBounds ctx.raw) (hist out : History)
    (stop : run marker ticks fuel block args s h hist = .ok (out, none)) :
    visits marker out = visits marker hist + fuel + 1 := by
  induction ticks generalizing fuel block args s hist with
  | zero => simp [run] at stop
  | succ n ih =>
    rw [run] at stop
    by_cases hf : (marker block && fuel == 0) = true
    · simp [hf] at stop
      obtain ⟨hm, hz⟩ := Bool.and_eq_true_iff.mp hf
      simp [visits, ← stop, hm, beq_iff_eq.mp hz]
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at stop
    cases he : interpretBlock block args s h with
    | fail op => simp [he] at stop
    | ub op => simp [he] at stop
    | ok p =>
      obtain ⟨s', action⟩ := p
      cases action with
      | «return» res => simp [he] at stop
      | branch res next =>
        by_cases hb : next.InBounds ctx.raw
        · simp only [he, dite_eq_left hb] at stop
          have more := ih _ next res s' hb _ stop
          cases hm : marker block <;> simp [visits, hm] at more hf ⊢ <;> omega
        · simp [he, hb] at stop

run_cmd do
  for name in [``run_sound, ``run_function_sound, ``run_exhausted] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end GhidraReplay.Codec
