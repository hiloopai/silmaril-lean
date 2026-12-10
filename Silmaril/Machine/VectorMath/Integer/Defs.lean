module

public import Silmaril.Machine.VectorMath.Arm.Defs
public import Silmaril.Machine.VectorMath.RVV.Defs

/-! # Same-width integer operations and saturation observations -/

@[expose] public section
namespace Silmaril.Machine.VectorMath
open Numeric

inductive IntOp where
  | sub | and | or | xor
  deriving DecidableEq, Repr

def IntOp.lane {w : Nat} (op : IntOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .sub => x - y
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y

/-- Unsigned saturating addition. The same overflow test feeds QC or vxsat. -/
def unsignedSatAdd {w : Nat} (x y : BitVec w) : BitVec w :=
  if x.uaddOverflow y then BitVec.allOnes w else x + y

namespace Neon
variable {e : Element}

def binary (op : IntOp) (x y : Data e) : Data e := Vec.zipWith op.lane x y

/-- AdvSIMD integer MLA excludes 64-bit lanes. -/
def mla (_ : e ≠ .e64) (acc x y : Data e) : Data e := Vec.zipWith3 (fun a b c => a + b * c) acc x y

def uqadd (x y : Data e) : Data e := Vec.zipWith unsignedSatAdd x y

def qcAfterUqadd (qc : Bool) (x y : Data e) : Bool :=
  qc || (List.finRange (lanes e)).any fun i => (x i).uaddOverflow (y i)

end Neon

namespace Sve
variable {s : Shape}

def binary (op : IntOp) (pg : Pred s) (off x y : Data s) : Data s :=
  select pg (Vec.zipWith op.lane x y) off

def mla (pg : Pred s) (acc x y : Data s) : Data s :=
  select pg (Vec.zipWith3 (fun a b c => a + b * c) acc x y) acc

/-- Predicated SVE2 UQADD merges into x and does not update FPSR.QC.
Use an all-true predicate for the unpredicated SVE value. -/
def uqadd (pg : Pred s) (x y : Data s) : Data s :=
  select pg (Vec.zipWith unsignedSatAdd x y) x

end Sve

namespace Rvv
variable {s : Shape}

def binary (op : IntOp) (c : Control s) (ones : Mask s) (old x y : Data s) : Data s :=
  write c ones old (Vec.zipWith op.lane x y)

def vmacc (c : Control s) (ones : Mask s) (acc x y : Data s) : Data s :=
  write c ones acc (Vec.zipWith3 (fun a b c => a + b * c) acc x y)

def vsaddu (c : Control s) (ones : Mask s) (old x y : Data s) : Data s :=
  write c ones old (Vec.zipWith unsignedSatAdd x y)

def vxsatAfterVsaddu (c : Control s) (vxsat : Bool) (x y : Data s) : Bool :=
  vxsat || (List.finRange s.vlmax).any fun i => c.active i && (x i).uaddOverflow (y i)

/-- RVV fixed-point rounding modes, independent of floating-point frm. -/
inductive Vxrm where
  | rnu | rne | rdn | rod
  deriving DecidableEq, Repr

/-- One discarded bit for VAADDU. On ties RNU rounds up, RNE to even,
RDN down, ROD to odd. The sum is formed before any truncation. -/
def Vxrm.half (mode : Vxrm) (n : Nat) : Nat :=
  let q := n / 2
  if n % 2 = 0 then q
  else match mode with
    | .rnu => q + 1
    | .rne => q + q % 2
    | .rdn => q
    | .rod => q + (1 - q % 2)

def vaaddu (c : Control s) (ones : Mask s) (mode : Vxrm) (old x y : Data s) : Data s :=
  write c ones old (fun i => BitVec.ofNat _ (mode.half ((x i).toNat + (y i).toNat)))

end Rvv
end Silmaril.Machine.VectorMath
