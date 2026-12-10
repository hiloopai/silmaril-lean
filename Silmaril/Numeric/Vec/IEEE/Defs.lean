module

public import Silmaril.Numeric.Vec.Defs
public import Silmaril.Numeric.Ieee754.Defs

/-! # Finite tuples of exact IEEE interchange encodings and per-lane results -/

@[expose] public section

namespace Silmaril.Numeric.Vec.IEEE

open Ieee754

variable {α : Type*} {n : Nat} {F : Std.Interchange}

def values (r : Vec (Result α) n) : Vec α n := map Result.value r

def flags (r : Vec (Result α) n) : Vec Flags n := map Result.flags r

/-- Select an entire result in each active lane. An inactive lane passes
through its supplied value with empty flags. This specifies observations only. -/
def masked (mask : Mask n) (r : Vec (Result α) n) (passthrough : Vec α n) : Vec (Result α) n :=
  select mask r (map Result.pure passthrough)

def add (mode : RoundingMode) (x y : Vec (Binary F) n) : Vec (Result (Binary F)) n :=
  zipWith (Binary.addWith mode) x y

def sub (mode : RoundingMode) (x y : Vec (Binary F) n) : Vec (Result (Binary F)) n :=
  zipWith (Binary.subWith mode) x y

def mul (mode : RoundingMode) (x y : Vec (Binary F) n) : Vec (Result (Binary F)) n :=
  zipWith (Binary.mulWith mode) x y

def div (mode : RoundingMode) (x y : Vec (Binary F) n) : Vec (Result (Binary F)) n :=
  zipWith (Binary.divWith mode) x y

def sqrt (mode : RoundingMode) (x : Vec (Binary F) n) : Vec (Result (Binary F)) n :=
  map (Binary.sqrtWith mode) x

/-- One rounding at each lane. -/
def fma (mode : RoundingMode) (x y z : Vec (Binary F) n) : Vec (Result (Binary F)) n :=
  zipWith3 (Binary.fmaWith mode) x y z

/-- Numeric conversion. The destination format is inferred from the result type. -/
def convert {G : Std.Interchange} (mode : RoundingMode) (x : Vec (Binary F) n) :
    Vec (Result (Binary G)) n :=
  map (Binary.convertWith mode) x

def ofInt (mode : RoundingMode) (x : Vec Int n) : Vec (Result (Binary F)) n :=
  map (Binary.ofIntWith mode) x

/-- Supply the invalid-input policy, destination range and inexact signaling choice. -/
def toInt (mode : RoundingMode) (policy : Std.IntOverflowPolicy) (t : Std.IntFormat)
    (exact : Bool) (x : Vec (Binary F) n) : Vec (Result Int) n :=
  map (Binary.toIntWith mode policy t exact) x

end Silmaril.Numeric.Vec.IEEE
