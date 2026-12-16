module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Guard.Room.Basic

/-! # Specializing the Core space check to a builtin result slice -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard

open Core Numerics

/-- After the depth and capacity checks, the last output index cannot wrap.
The guard permits exactly the Core grants and refusals, in their actual stores. -/
theorem room {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
    {ma : Nat} {mi : MemInst} {im : Image} {b : Bounds} {sig : Words.Signature}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im) (hb : b.valid)
    (inp : sig.inputs ≤ (im (.hdr .sp)).toNat)
    (cap : (im (.hdr .sp)).toNat - sig.inputs + sig.outputs ≤ b.data.toNat)
    (inc : sig.inputs < sig.outputs) :
    Spec P host s f (Room.emit (Write.slot sig.inputs (sig.outputs - 1)).emit)
      (fun u v => ∃ out, Step.Reserve P ma mi (need (im (.hdr .sp)).toNat sig) out ∧
        u = Room.postStore s ma out ∧ v = Room.flag out) :=
  Proofs.room hm rep hb inp cap inc

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard
