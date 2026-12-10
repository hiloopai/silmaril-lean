module

public import Silmaril.Machine.VectorMath.FP.Defs
public import Silmaril.X86.Intrinsics.FP.Defs

/-! # Optional comparison with packed x86 IEEE operations -/

@[expose] public section
namespace Silmaril.Machine.VectorMath.Relations
open Numeric Numeric.Ieee754

/-- One correspondence between names in the two operation families. -/
inductive Arithmetic where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def Arithmetic.x86 : Arithmetic → X86.Intrinsics.FP.Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

variable {F : Std.Interchange} {n : Nat}

def Arithmetic.vector (op : Arithmetic) (x y : FP.Values F n) : FP.Op F n :=
  match op with
  | .add => .add x y
  | .sub => .sub x y
  | .mul => .mul x y
  | .div => .div x y

/-- A packed comparison at an explicitly matched logical lane count. -/
structure Packed (F : Std.Interchange) (n : Nat) where
  width : X86.Intrinsics.Width
  layout : X86.Intrinsics.FP width.bits F
  count : n = width.bits / (F.w + F.t + 1)
  op : Arithmetic
  x : BitVec width.bits
  y : BitVec width.bits
  old : BitVec width.bits
  mask : X86.Intrinsics.Mask

namespace Packed
variable (p : Packed F n)

def read (x : BitVec p.width.bits) : FP.Values F n :=
  Vec.gather (Fin.cast p.count) (p.layout.read x)

def vector : FP.Op F n := p.op.vector (p.read p.x) (p.read p.y)

def active : Vec.Mask n := fun i => p.mask.active i.val

def off : FP.Values F n := fun i => ⟨p.mask.fallback (p.read p.old i).bits⟩

/-- Packed form with supplied rounding and no suppression of active exceptions. -/
def observed (m : FP.ArmMode) : FP.Output F n :=
  let r := p.layout.arith p.op.x86 (.supplied m.val) p.x p.y .packed p.mask p.old
  fun i => ⟨p.read r.value i, r.flags (Fin.cast p.count i)⟩

/-- NaN payloads and default signs may differ. Only enabled results need this check. -/
def NonNaN (m : FP.ArmMode) : Prop :=
  ∀ i, p.active i = true →
    (Std.deliverQ F.fmt .afterRounding m.val (p.vector.outcome m.val i)).1.isNaN = false

def SameUnderflow (m : FP.ArmMode) : Prop :=
  ∀ i, p.active i = true →
    (p.vector.arm m i).flags.underflow = (p.vector.riscv m.val i).flags.underflow

end Packed
end Silmaril.Machine.VectorMath.Relations
