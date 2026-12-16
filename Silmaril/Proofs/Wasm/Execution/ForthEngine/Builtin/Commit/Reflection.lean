module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Reflection
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Commit.Execution

/-! The Core prefix is independent of any later reductions. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Proofs

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {sig : Words.Signature} {ys : List Cell}

theorem forced {out : MemInst} {vs : List Val} {rest : List Admin}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (len : ys.length = sig.outputs) (ho : mem? im sig ys mi = some out) :
    Forced P host ⟨s, f, vals vs ++ vals (Words.operands ys) ++ expression (commit sig) ++ rest⟩
      ⟨s.setMem ma out, Write.applyFrame f ys, vals vs ++ vals [.i32 Status.ok.code] ++ rest⟩ := by
  obtain ⟨m, hw, _, _, rm, _⟩ := Write.steps (P := P) (host := host) mem rep local0 fits
  simp only [mem?, hw] at ho
  have hs : Step.writeMem m (Step.snapshot (Write.apply (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs) im ys)
      [] (headers sig)) = some out := by rw [headers_snapshot]; exact ho
  have put := Write.forced (P := P) (host := host) (vs := vs)
    (rest := expression (Step.writeBody (headers sig)) ++ rest) mem rep local0 fits hw
  have done := Step.Reflection.write_forced (P := P) (host := host) (vs := vs) (rest := rest)
    (args := []) (mem_after mem m ys) rm.positive rm.limit (fun _ h => rm.load h) rfl
    (headers_safe _ sig _) hs
  simp only [List.append_assoc, len, vals_append] at put done
  simpa only [commit, expression, List.map_append, List.append_assoc, Status.code, Store.setMem,
    List.set_set] using put.trans done

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Proofs
