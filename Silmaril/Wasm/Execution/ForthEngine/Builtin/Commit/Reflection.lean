module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Commit.Reflection

/-! # Forced Core reductions after a normal builtin return -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {sig : Words.Signature} {ys : List Cell}

/-- After a successful provider return, the entire commit is forced. Use
`Register.Forced.reaches` to cancel it at any non-stepping endpoint. -/
theorem forced {out : MemInst} {vs : List Val} {rest : List Admin}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (len : ys.length = sig.outputs) (ho : mem? im sig ys mi = some out) :
    Forced P host ⟨s, f, vals vs ++ vals (Words.operands ys) ++ expression (commit sig) ++ rest⟩
      ⟨s.setMem ma out, Write.applyFrame f ys, vals vs ++ vals [.i32 Status.ok.code] ++ rest⟩ :=
  Proofs.forced mem rep local0 fits len ho

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit
