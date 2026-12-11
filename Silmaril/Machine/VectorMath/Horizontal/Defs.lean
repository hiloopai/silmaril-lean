module

public import Silmaril.Machine.VectorMath.Arm.Defs
public import Silmaril.Machine.VectorMath.RVV.Defs

/-! # Rearrangement and integer sums over logical vector lanes -/

@[expose] public section
namespace Silmaril.Machine.VectorMath
open Numeric

namespace Neon
variable {e : Element}

/-- EXT on concatenated Q inputs, with the offset in whole lanes. -/
def ext (k : Fin (lanes e)) (x y : Data e) : Data e :=
  Vec.shuffle (fun i => if i.val + k.val < lanes e then .inl (i + k) else .inr (i + k)) x y

/-- Horizontal modular sum. The two-doubleword form uses scalar ADDP. -/
def sum (x : Data e) : BitVec e.bits :=
  Vec.reduce (· + ·) 0 x

end Neon

namespace Sve
variable {s : Shape}

/-- REV reverses the whole scalable vector. -/
def rev (x : Data s) : Data s := Vec.gather Fin.rev x

/-- UADDV zero-extends each selected lane and sums modulo 2^64. -/
def uaddv (pg : Pred s) (x : Data s) : BitVec 64 :=
  Vec.reduce (· + ·) 0 (Vec.select pg (Vec.map (BitVec.setWidth 64) x) (Vec.broadcast 0))

end Sve

namespace Rvv
variable {s : Shape}

/-- VRGATHER.VV uses unsigned SEW-bit indices and can read past VL. -/
def vrgather (c : Control s) (ones : Mask s) (old src idx : Data s) : Data s :=
  write c ones old fun i =>
    if h : (idx i).toNat < s.vlmax then src ⟨(idx i).toNat, h⟩ else 0

/-- VREDSUM.VS observed only at destination element zero. VL=0 keeps
the old destination. With positive VL the scalar seed participates
regardless of bit zero of the source mask. -/
def vredsum (c : Control s) (old seed : BitVec s.sew.bits) (x : Data s) : BitVec s.sew.bits :=
  if c.vl.val = 0 then old else
    Vec.reduce (· + ·) seed (Vec.select c.active x (Vec.broadcast 0))

end Rvv
end Silmaril.Machine.VectorMath
