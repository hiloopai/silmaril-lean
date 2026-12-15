module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Write.Reflection

/-! # Forced Core reductions after a normal builtin return -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Write

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {inputs : Nat}

/-- The entire result slice is written along a forced path. Each step is
unique even when the surrounding computation is nondeterministic. -/
theorem forced {ys : List Cell} {vs : List Val} {rest : List Admin} {out : MemInst}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (hw : applyMem? (im (.hdr .sp) - BitVec.ofNat 32 inputs) mi ys = some out) :
    Forced P host ⟨s, f, vals vs ++ vals (Words.operands ys) ++ expression (emit inputs ys.length) ++ rest⟩
      ⟨s.setMem ma out, applyFrame f ys, vals vs ++ rest⟩ :=
  Proofs.forced mem rep local0 fits hw

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Write
