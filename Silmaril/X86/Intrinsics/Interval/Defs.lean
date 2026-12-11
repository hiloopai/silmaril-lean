module

public import Silmaril.Numeric.Interval.Arithmetic.Defs
public import Silmaril.X86.Intrinsics.FP.Defs

/-! # One interval per XMM register under common upward rounding -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.IntervalAdd

open Numeric Numeric.Ieee754

/-- The two observed lanes of one interval. -/
structure Slots (F : Std.Interchange) where
  fp : FP 128 F
  lower : fp.Index
  upper : fp.Index
  distinct : lower ≠ upper

def ps : Slots .binary32 := ⟨FP.ps .xmm, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
def pd : Slots .binary64 := ⟨FP.pd .xmm, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩

variable {F : Std.Interchange}

/-- Replicate the upper lane in spare slots so their flags are redundant. -/
def encode (p : Slots F) (lo hi : Binary F) : BitVec 128 :=
  p.fp.pack fun k => if k = p.lower then -lo else hi

def decode (p : Slots F) (r : BitVec 128) : Interval F :=
  .cc (-(p.fp.read r p.lower)) (p.fp.read r p.upper)

/-- Raw register operation. Its scalar equivalence requires finite inputs. -/
def packed (p : Slots F) (l u v w : Binary F) : Result (Interval F) :=
  let r := p.fp.arith .add (.supplied .towardPositive) (encode p l u) (encode p v w)
  ⟨decode p r.value, r.raised⟩

/-- Reference using different scalar rounding directions. -/
def scalar (l u v w : Binary F) : Result (Interval F) :=
  let low := Binary.addWith .towardNegative l v
  let high := Binary.addWith .towardPositive u w
  ⟨.cc low.value high.value, low.flags.union high.flags⟩

/-- Handle exceptional intervals before invoking the arithmetic kernel. -/
def guarded (f : Binary F → Binary F → Binary F → Binary F → Result (Interval F))
    (i j : Interval F) : Result (Interval F) :=
  match i.normalize, j.normalize with
  | .cc l u, .cc v w =>
    match Interval.finiteBounds? l u, Interval.finiteBounds? v w with
    | some _, some _ => f l u v w
    | _, _ => .pure (Interval.entire F)
  | _, _ => .pure (i.add j)

def add (p : Slots F) (i j : Interval F) := guarded (packed p) i j

/-- Preconditions supplied by a caller. These booleans do not read MXCSR. -/
def Supported (env : Environment) (allMasked daz ftz : Bool) : Prop :=
  env.rounding = .towardPositive ∧ env.tininess = .afterRounding ∧
    allMasked = true ∧ daz = false ∧ ftz = false
  deriving Decidable

/-- Reject unsupported modes. Accumulate only the five modeled IEEE flags. -/
def checked (p : Slots F) (env : Environment) (allMasked daz ftz : Bool)
    (i j : Interval F) : Option (Interval F × Environment) :=
  if Supported env allMasked daz ftz then
    let r := add p i j
    some (r.value, env.raiseFlags r.flags)
  else none

end Silmaril.X86.Intrinsics.IntervalAdd
