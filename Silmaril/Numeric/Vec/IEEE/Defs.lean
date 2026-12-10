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

end Silmaril.Numeric.Vec.IEEE
