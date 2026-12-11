module

public import Silmaril.Machine.VectorMath.Element.Defs
public import Silmaril.Numeric.Vec.Defs

/-! # RVV 1.0 logical groups for ELEN = 64 and vstart = 0 -/

@[expose] public section
namespace Silmaril.Machine.VectorMath.Rvv

inductive Lmul where
  | mf8 | mf4 | mf2 | m1 | m2 | m4 | m8
  deriving DecidableEq, Repr

/-- Eight times LMUL. -/
def Lmul.eighths : Lmul → Nat
  | .mf8 => 1
  | .mf4 => 2
  | .mf2 => 4
  | .m1 => 8
  | .m2 => 16
  | .m4 => 32
  | .m8 => 64

/-- VLEN is 128 through 65536 bits in powers of two.
Fractional LMUL admits SEW up to LMUL × ELEN. -/
structure Shape where
  logQuads : Fin 10
  sew : Element
  lmul : Lmul
  supported : sew.bits ≤ 8 * lmul.eighths

def Shape.vlen (s : Shape) := 128 * 2 ^ s.logQuads.val
def Shape.vlmax (s : Shape) := s.vlen * s.lmul.eighths / (8 * s.sew.bits)

/-- Only the logical group is observed, including the tail up to VLMAX. -/
abbrev Data (s : Shape) := Numeric.Vec (BitVec s.sew.bits) s.vlmax
abbrev Mask (s : Shape) := Numeric.Vec.Mask s.vlmax

inductive Policy where
  | undisturbed | agnostic
  deriving DecidableEq, Repr

/-- Pass the all-true mask for unmasked operations. VL is already selected. -/
structure Control (s : Shape) where
  vl : Fin (s.vlmax + 1)
  enabled : Mask s
  masked : Policy
  tail : Policy

variable {s : Shape}

def Control.active (c : Control s) (i : Fin s.vlmax) : Bool :=
  i.val < c.vl.val && c.enabled i

/-- Inactive data policy. With zero VL even the tail must be preserved. -/
def Control.inactive (c : Control s) (i : Fin s.vlmax) : Policy :=
  if c.vl.val = 0 then .undisturbed
  else if i.val < c.vl.val then c.masked else c.tail

/-- Relational contract for ordinary data destinations. -/
def DataResult (c : Control s) (old on out : Data s) : Prop :=
  ∀ i, if c.active i then out i = on i
    else out i = old i ∨ (c.inactive i = .agnostic ∧ out i = BitVec.allOnes _)

/-- Each agnostic lane independently keeps its old value or takes all ones. -/
def write (c : Control s) (ones : Mask s) (old on : Data s) : Data s :=
  fun i => if c.active i then on i
    else if c.inactive i = .agnostic ∧ ones i then BitVec.allOnes _ else old i

def vadd (c : Control s) (ones : Mask s) (old x y : Data s) : Data s :=
  write c ones old (Numeric.Vec.zipWith (· + ·) x y)

/-- Comparison tails ignore vta and may also take the result at VL = VLMAX.
At that length a masked-off comparison still obeys vma. -/
def CompareResult (c : Control s) (old on out : Mask s) : Prop :=
  ∀ i, if c.active i then out i = on i
    else out i = old i ∨ (c.vl.val ≠ 0 ∧
      (if i.val < c.vl.val then c.masked = .agnostic ∧ out i = true
       else out i = true ∨ (c.enabled i = true ∧ out i = on i)))

/-- An executable witness preserving every inactive bit. -/
def vmseq (c : Control s) (old : Mask s) (x y : Data s) : Mask s :=
  fun i => if c.active i then x i == y i else old i

end Silmaril.Machine.VectorMath.Rvv
