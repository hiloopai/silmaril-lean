module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Thms
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms

/-! Compose result stores and the ordinary two-header commit. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {sig : Words.Signature} {ys : List Cell}

theorem headers_safe (im : Image) (sig : Words.Signature) (pages : Nat) :
    Step.WritesSafe im [] pages (headers sig) := by
  simp [Step.WritesSafe, headers, Write.slot, Step.sp, Step.back, Step.advance, Step.next,
    Step.pc, Step.Dest.safe, Step.Term.safe, Step.Bin.allowed]

theorem headers_snapshot (base : Cell) (im : Image) (ys : List Cell) (sig : Words.Signature) :
    Step.snapshot (Write.apply base im ys) [] (headers sig) =
      Step.snapshot im [] (headers sig) := by
  simp [Step.snapshot, headers, Write.slot, Step.sp, Step.back, Step.advance, Step.next,
    Step.pc, Step.Dest.eval, Step.Term.eval]

private theorem headers_mem (rep : Memory.Rep mi im) (sp pc : Cell) :
    ∃ out, Step.writeMem mi [(.hdr .sp, sp), (.hdr .pc, pc)] = some out ∧
      out.type = mi.type ∧ out.pages = mi.pages ∧
      Memory.Rep out ((im.put (.hdr .sp) sp).put (.hdr .pc) pc) := by
  obtain ⟨b, hb, rb, sb⟩ := rep.store (Loc.hdr_fits .sp rep.positive) sp
  obtain ⟨d, hd, rd, sd⟩ := rb.store (Loc.hdr_fits .pc rb.positive) pc
  refine ⟨{ mi with bytes := d }, ?_, rfl, ?_, rd⟩
  · simp [Step.writeMem, hb, hd]
  · simp [MemInst.pages, sd, sb]

theorem mem_after (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (m : MemInst) (ys : List Cell) :
    (s.setMem ma m).mem? (Write.applyFrame f ys) ⟨0⟩ = some (ma, m) := by
  obtain ⟨hf, hs⟩ := Store.mem?_spec mem
  obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hs
  simp [Store.mem?, Store.setMem, hf, List.getElem?_set_self h]

theorem steps (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 i)).fits mi.pages)
    (len : ys.length = sig.outputs) :
    ∃ mi', mem? im sig ys mi = some mi' ∧ mi'.type = mi.type ∧ mi'.pages = mi.pages ∧
      Memory.Rep mi' (image im sig ys) ∧
      Steps P host ⟨s, f, vals (Words.operands ys) ++ expression (commit sig)⟩
        ⟨s.setMem ma mi', Write.applyFrame f ys, vals [.i32 Status.ok.code]⟩ := by
  let base := im (.hdr .sp) - BitVec.ofNat 32 sig.inputs
  obtain ⟨m, hw, ht, hp, rm, put⟩ := Write.steps (P := P) (host := host) mem rep local0 fits
  obtain ⟨out, ho, ht', hp', ro⟩ := headers_mem rm (base + BitVec.ofNat 32 sig.outputs) (im (.hdr .pc) + 1)
  change Step.writeMem m (Step.snapshot im [] (headers sig)) = some out at ho
  refine ⟨out, ?_, ht'.trans ht, hp'.trans hp, ro, ?_⟩
  · simp only [mem?, hw]
    exact ho
  · have update := Step.write_eval (P := P) (host := host) (args := []) (mem_after mem m ys)
      rm.positive rm.limit (fun _ h => rm.load h) rfl (headers_safe _ sig _) (by rw [headers_snapshot]; exact ho)
    rw [len] at put
    have run := (put.ctxtInstrs (vs := []) (rest := expression (Step.writeBody (headers sig)))).trans update
    simpa only [commit, expression, List.map_append, vals, List.map_nil, List.nil_append, List.append_assoc,
      Status.code, Store.setMem, List.set_set] using run

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Proofs
