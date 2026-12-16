module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Read.Reflection.Basic

/-! # Deterministic loads before a possibly nondeterministic provider -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Read

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {inputs : Nat}

/-- In any continuation and above any operand prefix, each stack load has
a unique successor. The store and caller frame are unchanged. -/
theorem forced (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (fits : ∀ i : Nat, i < inputs →
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (vs : List Val) (rest : List Admin) :
    Forced P host ⟨s, f, vals vs ++ expression (emit inputs) ++ rest⟩
      ⟨s, f, vals vs ++ vals (Words.operands (cells (im (.hdr .sp) - BitVec.ofNat 32 inputs) im inputs)) ++ rest⟩ :=
  Proofs.forced mem rep fits vs rest

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Read
