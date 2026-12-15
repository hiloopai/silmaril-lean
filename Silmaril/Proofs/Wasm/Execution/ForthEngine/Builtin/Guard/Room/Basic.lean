module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
import Silmaril.Wasm.Execution.ForthEngine.Memory.Room.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms

/-! # Specializing the Core space check to a builtin result slice -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Proofs

open Core Numerics

theorem room {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
    {ma : Nat} {mi : MemInst} {im : Image} {b : Bounds} {sig : Words.Signature}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im) (hb : b.valid)
    (inp : sig.inputs ≤ (im (.hdr .sp)).toNat)
    (cap : (im (.hdr .sp)).toNat - sig.inputs + sig.outputs ≤ b.data.toNat)
    (inc : sig.inputs < sig.outputs) :
    Spec P host s f (Room.emit (Write.slot sig.inputs (sig.outputs - 1)).emit)
      (fun u v => ∃ out, Step.Reserve P ma mi (need (im (.hdr .sp)).toNat sig) out ∧
        u = Room.postStore s ma out ∧ v = Room.flag out) := by
  let last := Write.slot sig.inputs (sig.outputs - 1)
  let n := (im (.hdr .sp)).toNat - sig.inputs + sig.outputs - 1
  have small : n < maxSlots.toNat := by
    have maxData := BitVec.le_def.mp hb.2.1
    unfold n
    omega
  have bound : BitVec.ofNat 32 n < maxSlots := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small.trans maxSlots.isLt)]
    exact small
  have value : last.eval im [] = BitVec.ofNat 32 n := by
    change im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 (sig.outputs - 1) = _
    have sub := BitVec.ofNat_sub_ofNat_of_le (im (.hdr .sp)).toNat sig.inputs
      (inp.trans_lt (im (.hdr .sp)).isLt) inp
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at sub
    rw [sub, ← BitVec.ofNat_add]
    congr 1
    unfold n
    omega
  have forced (vs : List Val) (rest : List Admin) :
      Register.Forced P host ⟨s, f, vals vs ++ expression last.emit ++ rest⟩
        ⟨s, f, vals (vs ++ [.i32 (BitVec.ofNat 32 n)]) ++ rest⟩ := by
    rw [← value]
    exact Step.Reflection.term_forced hm rep.positive rep.limit (fun _ h => rep.load h)
      (by simp) ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩
  have eval : EvalExpr P host s f last.emit s f [.i32 (BitVec.ofNat 32 n)] := by
    simpa [EvalExpr] using (forced [] []).steps
  intro rest z quiet
  have spec := Memory.emit_seq_iff (vs := []) (rest := rest) (Memory.NeedInv.of_forced forced)
    eval hm bound rep.mem32 rep.limit quiet
  simp only [need, ite_eq_left inc, Step.Reserve]
  constructor
  · intro run
    obtain ⟨out, grant, tail⟩ := spec.mp run
    exact ⟨_, _, ⟨out, grant, rfl, rfl⟩, tail⟩
  · rintro ⟨_, _, ⟨out, grant, rfl, rfl⟩, tail⟩
    exact spec.mpr ⟨out, grant, tail⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Proofs
