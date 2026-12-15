module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Commit.Execution

/-! # Exact result, memory and frame on return from a builtin -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit

open Core Numerics

/-- Given space for all declared results, the Core commit consumes those
results, updates the headers and leaves status zero. No allocation occurs. -/
theorem steps {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
    {ma : Nat} {mi : MemInst} {im : Image} {sig : Words.Signature} {ys : List Cell}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (len : ys.length = sig.outputs) :
    ∃ mi', mem? im sig ys mi = some mi' ∧ mi'.type = mi.type ∧ mi'.pages = mi.pages ∧
      Memory.Rep mi' (image im sig ys) ∧
      Steps P host ⟨s, f, vals (Words.operands ys) ++ expression (commit sig)⟩
        ⟨s.setMem ma mi', Write.applyFrame f ys, vals [.i32 Status.ok.code]⟩ :=
  Proofs.steps mem rep local0 fits len

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit
