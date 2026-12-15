module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms

/-! # Deterministic loads before a possibly nondeterministic provider -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Proofs

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {inputs : Nat}

private theorem scalar (inputs : Nat) : ∀ i ∈ emit inputs, Step.Reflection.Scalar i := by
  intro i hmem
  obtain ⟨idx, _, hi⟩ := List.mem_flatMap.mp hmem
  clear hmem
  revert i
  simp [Step.Term.emit, Step.slotAddr, Step.headerAddr, Write.slot, Step.back, Step.sp,
    Step.load32]
  repeat' constructor

theorem forced (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (fits : ∀ i : Nat, i < inputs →
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (vs : List Val) (rest : List Admin) :
    Forced P host ⟨s, f, vals vs ++ expression (emit inputs) ++ rest⟩
      ⟨s, f, vals vs ++ vals (Words.operands (cells (im (.hdr .sp) - BitVec.ofNat 32 inputs) im inputs)) ++ rest⟩ := by
  rw [← vals_append]
  exact Step.Reflection.scalar_forced (scalar inputs) (Read.steps mem rep fits)

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Proofs
