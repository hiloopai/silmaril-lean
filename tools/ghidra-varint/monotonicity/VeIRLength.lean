module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
public import Length.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity.VeIRLength

open Veir GhidraReplay
variable {ctx : WfIRContext OpCode} {fn : OperationPtr}

/-- Accept only a non-poison i64 in the returned RAX slot. Keep the actual memory. -/
def project (result : Interp (MemoryState × Array RuntimeValue)) : Option (MemoryState × UInt64) :=
  match result with
  | .ok (mem, slots) =>
    match (slots[1]? : Option RuntimeValue) with
    | some (RuntimeValue.int width (.val w)) => if width = 64 then some (mem, w.toNat.toUInt64) else none
    | _ => none
  | _ => none

def length (shape : Length.inspect ctx.raw fn = Length.emitted) (mem : MemoryState) (x : UInt64) :=
  project (interpretFunction (FunctionOp.of fn ctx.raw (Length.header shape).2.1)
    (encode { rdi := x.toNat }) mem (Length.header shape).1)

theorem projection (shape : Length.inspect ctx.raw fn = Length.emitted)
    (mem : MemoryState) (x : UInt64) : length shape mem x = some (mem, measured x) := by
  obtain ⟨r, _, run, slot⟩ := Length.length_eq shape x mem
  unfold length
  rw [run]
  simp [project, slot]

/-- The arbitrary VeIR memory is available unchanged for the next length.
The short codec calls still use the raw interpreter. -/
def machine (shape : Length.inspect ctx.raw fn = Length.emitted) (mem : MemoryState) :
    Machine Invocation
  | .length x, s, _, h => ∃ m n, length shape mem x = some (m, n) ∧ h = .ok (n, s)
  | .codec e x, s, l, h => pcode (.codec e x) s l h

theorem certified (shape : Length.inspect ctx.raw fn = Length.emitted) (mem : MemoryState) :
    Exact (machine shape mem) := by
  intro c s l hc h
  cases c with
  | length x => simp [machine, lower, projection, Short.callSpec, and_assoc]
  | put x => exact pcode_exact (.put x) s l hc h
  | get => exact pcode_exact .get s l hc h

theorem order (shape : Length.inspect ctx.raw fn = Length.emitted) (mem : MemoryState)
    {d : Domain} {p q : Program Short.Call} (hp : AdmittedOn d p) (hq : AdmittedOn d q) :
    RefinesOn d (runs (machine shape mem) (compile p)) (runs (machine shape mem) (compile q)) ↔
      RefinesOn d (translated p) (translated q) :=
  (certified shape mem).refinement_iff hp hq

#print axioms projection
#print axioms order

end Silmaril.Machine.Ghidra.Varint.Monotonicity.VeIRLength
