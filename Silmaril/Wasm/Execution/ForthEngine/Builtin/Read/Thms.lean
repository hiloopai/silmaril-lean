module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Read.Basic
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Read.Image

/-! # Correctness of the argument order at the imported word boundary -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Read

open Core Numerics

@[simp] theorem cells_length (base : Cell) (im : Image) (inputs : Nat) :
    (cells base im inputs).length = inputs := by
  simp [cells]

theorem cells_getElem? (base : Cell) (im : Image) {inputs i : Nat} (hi : i < inputs) :
    (cells base im inputs)[i]? =
      some (im (.slot .data (base + BitVec.ofNat 32 (inputs - 1 - i)))) := by
  rw [cells, List.getElem?_reverse (by simpa using hi)]
  simp [List.getElem?_range (show inputs - 1 - i < inputs by omega)]

@[simp] theorem cells_put_hdr (base : Cell) (im : Image) (h : Header) (v : Cell) (n : Nat) :
    cells base (im.put (.hdr h) v) n = cells base im n := by
  simp [cells, Image.put]

/-- Extract the input prefix of the entire Forth stack. -/
theorem cells_take (depth : Cell) (im : Image) {inputs : Nat} (h : inputs ≤ depth.toNat) :
    cells (depth - BitVec.ofNat 32 inputs) im inputs = (cells 0 im depth.toNat).take inputs :=
  Proofs.cells_take depth im h

/-- A non-wrapping write followed by a read recovers every returned cell in order. -/
theorem cells_apply (base : Cell) (im : Image) (ys : List Cell)
    (bound : base.toNat + ys.length ≤ 2 ^ 32) :
    cells base (Write.apply base im ys) ys.length = ys :=
  Proofs.cells_apply base im ys bound

/-- A word replaces just the input prefix. This holds also for zero inputs or outputs. -/
theorem cells_replace (depth : Cell) (im : Image) (ys : List Cell) {inputs : Nat}
    (h : inputs ≤ depth.toNat) (bound : depth.toNat - inputs + ys.length ≤ 2 ^ 32) :
    cells 0 (Write.apply (depth - BitVec.ofNat 32 inputs) im ys) (depth.toNat - inputs + ys.length)
      = ys ++ (cells 0 im depth.toNat).drop inputs :=
  Proofs.cells_replace depth im ys h bound

/-- Loading the accessible slice in operand order leaves the store and caller intact. -/
theorem steps {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
    {ma : Nat} {mi : MemInst} {im : Image} {inputs : Nat}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (fits : ∀ i : Nat, i < inputs →
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages) :
    EvalExpr P host s f (emit inputs) s f
      (Words.operands (cells (im (.hdr .sp) - BitVec.ofNat 32 inputs) im inputs)) :=
  Proofs.steps mem rep fits

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Read
