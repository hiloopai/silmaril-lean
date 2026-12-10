module

public import Silmaril.Machine.VectorMath.Arm.Defs
public import Silmaril.Machine.VectorMath.RVV.Defs
public import Silmaril.Numeric.Vec.IEEE.Defs

/-! # Same-width IEEE vector operations with per-lane status -/

@[expose] public section
namespace Silmaril.Machine.VectorMath
open Numeric Numeric.Ieee754

namespace FP

/-- Only binary32 and binary64 at the corresponding element width. -/
inductive Format : Element → Type where
  | single : Format .e32
  | double : Format .e64

def Format.ieee {e : Element} : Format e → Std.Interchange
  | .single => .binary32
  | .double => .binary64

/-- FPCR.RMode has four directions. RISC-V frm also admits ties to away. -/
abbrev ArmMode := {m : RoundingMode // m ≠ .nearestTiesToAway}

abbrev Values (F : Std.Interchange) (n : Nat) := Vec (Binary F) n
abbrev Integers (F : Std.Interchange) (n : Nat) := Vec (BitVec (F.w + F.t + 1)) n
abbrev Output (F : Std.Interchange) (n : Nat) := Vec (Result (Binary F)) n

/-- The arithmetic is uniform across lanes. FMA takes the addend last.
Integer conversions interpret a same-width source. -/
inductive Op (F : Std.Interchange) (n : Nat) where
  | add (x y : Values F n)
  | sub (x y : Values F n)
  | mul (x y : Values F n)
  | div (x y : Values F n)
  | fma (x y z : Values F n)
  | signed (x : Integers F n)
  | unsigned (x : Integers F n)

variable {F : Std.Interchange} {n : Nat}

/-- All exact operations come from the IEEE core. No intermediate rounding of FMA. -/
def Op.outcome (op : Op F n) (mode : RoundingMode) (i : Fin n) : Std.Exact ℚ :=
  match op with
  | .add x y => Std.exactAdd mode (x i).datum (y i).datum
  | .sub x y => Std.exactSub mode (x i).datum (y i).datum
  | .mul x y => Std.exactMul (x i).datum (y i).datum
  | .div x y => Std.exactDiv (x i).datum (y i).datum
  | .fma x y z => Std.exactFma true mode (x i).datum (y i).datum (z i).datum
  | .signed x => Std.exactOfInt (x i).toInt
  | .unsigned x => Std.exactOfInt (x i).toNat

/-- Default-NaN Arm profile with gradual underflow and tininess before rounding. -/
def armDeliver (F : Std.Interchange) (m : ArmMode) (x : Std.Exact ℚ) : Result (Binary F) :=
  let p := Std.deliverQ F.fmt .beforeRounding m.val x
  ⟨Binary.ofFields F (F.encode p.1), p.2⟩

def Op.arm (op : Op F n) (m : ArmMode) : Output F n :=
  Vec.map (armDeliver F m) (op.outcome m.val)

def Op.riscv (op : Op F n) (m : RoundingMode) : Output F n :=
  match op with
  | .add x y => Vec.IEEE.add m x y
  | .sub x y => Vec.IEEE.sub m x y
  | .mul x y => Vec.IEEE.mul m x y
  | .div x y => Vec.IEEE.div m x y
  | .fma x y z => Vec.IEEE.fma m x y z
  | .signed x => Vec.IEEE.ofInt m (Vec.map BitVec.toInt x)
  | .unsigned x => Vec.IEEE.ofInt m (Vec.map (fun b => (b.toNat : Int)) x)

/-- Five newly raised IEEE flags. No QC, vxsat or trap state. -/
def raised (r : Output F n) : Flags :=
  Flags.ofFunction fun e => (List.finRange n).any fun i => (r i).flags.contains e

end FP

def Neon.fp {e : Element} (f : FP.Format e) (m : FP.ArmMode) (op : FP.Op f.ieee (Neon.lanes e)) :
    FP.Output f.ieee (Neon.lanes e) :=
  op.arm m

/-- Provide the merging operand or positive zeros as the inactive input.
This describes only forms that suppress inactive IEEE exceptions. -/
def Sve.fp {s : Sve.Shape} (f : FP.Format s.element) (m : FP.ArmMode)
    (pg : Sve.Pred s) (off : FP.Values f.ieee s.lanes) (op : FP.Op f.ieee s.lanes) :
    FP.Output f.ieee s.lanes :=
  Vec.IEEE.masked pg (op.arm m) off

/-- Agnostic all-ones bits are written without interpreting them as FP operands. -/
def Rvv.fp {s : Rvv.Shape} (f : FP.Format s.sew) (m : RoundingMode) (c : Rvv.Control s)
    (ones : Rvv.Mask s) (old : FP.Values f.ieee s.vlmax) (op : FP.Op f.ieee s.vlmax) :
    FP.Output f.ieee s.vlmax :=
  Vec.IEEE.masked c.active (op.riscv m) fun i =>
    if c.inactive i = .agnostic ∧ ones i then ⟨BitVec.allOnes _⟩ else old i

end Silmaril.Machine.VectorMath
