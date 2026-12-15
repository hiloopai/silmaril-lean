module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Source.Preflight
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Thms

/-! Agreement on the argument slice, result order and byte stores. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs

open Core

variable {q : Machine.State} {im : Image} {sig : Words.Signature} {id : Cell}
  {ys : List Cell}

theorem args (h : Machine.Rep im q) (hp : sig.inputs ≤ q.data.length) :
    Invoke.args im sig = (request q id sig).args.map Val.i32 := by
  unfold Invoke.args Read.cells Words.operands
  rw [List.reverse_reverse]
  exact congrArg (List.map Val.i32) (h.arguments hp)

theorem written_eq (h : Machine.Rep im q) (hp : sig.inputs ≤ q.data.length)
    (len : ys.length = sig.outputs) (mi : MemInst) :
    written q (request q id sig).args ys mi = Commit.mem? im sig ys mi := by
  have base := h.baseIndex hp
  unfold Machine.index at base
  simp only [written, request, List.length_reverse, List.length_take, Nat.min_eq_left hp, len,
    Commit.mem?, Step.snapshot, headers, Step.advance, Step.next, Step.pc, Write.slot, Step.back,
    Step.sp, List.map_cons, List.map_nil, Step.Dest.eval, Step.Term.eval, Step.Bin.apply,
    base, h.pc, BitVec.ofNat_add]

theorem replaced {b : Bounds} (h : Machine.Rep im q) (hp : sig.inputs ≤ q.data.length)
    (cap : q.data.length - sig.inputs + sig.outputs ≤ b.data.toNat) (len : ys.length = sig.outputs) :
    Machine.Rep (Commit.image im sig ys) (Machine.commit q (request q id sig) ys.reverse) := by
  have down : Machine.WritesDown Write.apply := ⟨fun _ _ => rfl, Write.apply_cons⟩
  have limit : q.data.length - sig.inputs + ys.length < 2 ^ 32 :=
    len.symm ▸ Nat.lt_of_le_of_lt cap b.data.isLt
  simpa only [Commit.image, h.pc, Machine.index, Machine.commit, request, List.reverse_reverse,
    len] using h.replace down hp ys limit

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs
