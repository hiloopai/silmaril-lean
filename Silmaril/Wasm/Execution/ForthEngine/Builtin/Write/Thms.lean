module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Concrete
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Write.Image
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Write.Execution

/-! # Placement of imported results and exact Core writeback -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Write

open Core Numerics

theorem apply_other (base : Cell) (im : Image) (ys : List Cell) {q : Loc}
    (h : ∀ i < ys.length, q ≠ .slot .data (base + BitVec.ofNat 32 i)) :
    apply base im ys q = im q :=
  Proofs.apply_other base im ys h

@[simp] theorem apply_hdr (base : Cell) (im : Image) (ys : List Cell) (h : Header) :
    apply base im ys (.hdr h) = im (.hdr h) :=
  apply_other base im ys (by simp)

@[simp] theorem apply_lane (base : Cell) (im : Image) (ys : List Cell) {l : Lane}
    (h : l ≠ .data) (q : Cell) :
    apply base im ys (.slot l q) = im (.slot l q) :=
  apply_other base im ys (by simp [h])

/-- Data outside the result slice survives, including the entire deeper stack. -/
theorem apply_outside (base : Cell) (im : Image) (ys : List Cell) (q : Cell)
    (hb : base.toNat + ys.length ≤ 2 ^ 32)
    (hq : q.toNat < base.toNat ∨ base.toNat + ys.length ≤ q.toNat) :
    apply base im ys (.slot .data q) = im (.slot .data q) :=
  Proofs.apply_outside base im ys q hb hq

/-- Slot zero of the result slice receives the first declared Wasm result. -/
theorem apply_slot (base : Cell) (im : Image) (ys : List Cell) (i : Nat)
    (hb : base.toNat + ys.length ≤ 2 ^ 32) (hi : i < ys.length) :
    apply base im ys (.slot .data (base + BitVec.ofNat 32 i)) = ys[ys.length - 1 - i] :=
  Proofs.apply_slot base im ys i hb hi

@[simp] theorem applyFrame_module (f : Frame) (ys : List Cell) :
    (applyFrame f ys).module = f.module := by
  induction ys generalizing f with
  | nil => rfl
  | cons _ _ ih => simp [applyFrame, ih, Frame.setLocal]

@[simp] theorem applyFrame_length (f : Frame) (ys : List Cell) :
    (applyFrame f ys).locals.length = f.locals.length := by
  induction ys generalizing f with
  | nil => rfl
  | cons _ _ ih => simp [applyFrame, ih, Frame.setLocal]

/-- With the output slots allocated, the generated stores consume exactly the
Wasm results. Only the VM memory and the scratch local can change. -/
theorem steps {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
    {ma : Nat} {mi : MemInst} {im : Image} {inputs : Nat} {ys : List Cell}
    (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length)
    (fits : ∀ i < ys.length, (Loc.slot .data
      (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages) :
    ∃ mi', applyMem? (im (.hdr .sp) - BitVec.ofNat 32 inputs) mi ys = some mi' ∧
      mi'.type = mi.type ∧ mi'.pages = mi.pages ∧
      Memory.Rep mi' (apply (im (.hdr .sp) - BitVec.ofNat 32 inputs) im ys) ∧
      Steps P host ⟨s, f, vals (Words.operands ys) ++ expression (emit inputs ys.length)⟩
        ⟨s.setMem ma mi', applyFrame f ys, []⟩ :=
  Proofs.steps mem rep local0 fits

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Write
