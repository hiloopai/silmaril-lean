module

public import Silmaril.Numeric.Vec.Defs
public import Init.Data.BitVec.Basic

/-! # Modular integer arithmetic, masks and width changes -/

@[expose] public section

namespace Silmaril.Numeric.Vec.Word

variable {w n : Nat}

def add (x y : Vec (BitVec w) n) : Vec (BitVec w) n :=
  zipWith (· + ·) x y

def sub (x y : Vec (BitVec w) n) : Vec (BitVec w) n :=
  zipWith (· - ·) x y

def mul (x y : Vec (BitVec w) n) : Vec (BitVec w) n :=
  zipWith (· * ·) x y

def ult (x y : Vec (BitVec w) n) : Mask n :=
  zipWith BitVec.ult x y

def slt (x y : Vec (BitVec w) n) : Mask n :=
  zipWith BitVec.slt x y

/-- Zero-extend on widening and keep the low bits on narrowing. -/
def resizeUnsigned (v : Nat) (x : Vec (BitVec w) n) : Vec (BitVec v) n :=
  map (BitVec.setWidth v) x

/-- Sign-extend on widening and keep the low bits on narrowing. -/
def resizeSigned (v : Nat) (x : Vec (BitVec w) n) : Vec (BitVec v) n :=
  map (BitVec.signExtend v) x

end Silmaril.Numeric.Vec.Word
