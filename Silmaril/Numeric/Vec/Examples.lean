module

import Silmaril.Numeric.Vec.Thms

open Silmaril.Numeric

/-- Selection happens in source order; reduction happens in output order. -/
example {m n : Nat} (p : Fin m → Fin n) (mask : Vec.Mask n) (x y : Vec Int n) :
    Vec.reduce (· - ·) 7 (Vec.gather p (Vec.select mask
      (Vec.mapIdx (fun j a => a + (j.val : Int)) x) y)) =
    Fin.foldl m (fun acc i =>
      acc - (if mask (p i) then x (p i) + (p i).val else y (p i))) 7 := by
  simp only [devectorize]

private def digits : Vec Nat 3 := fun i => i.val + 1
private def middle : Vec.Mask 3 := fun i => i.val == 1

example : Vec.reduce (fun a b => 10 * a + b) 0
    (Vec.gather Fin.rev (Vec.select middle (Vec.broadcast 9) digits)) = 391 := by
  decide +kernel

example : Vec.reduce (· - ·) 17 (Vec.broadcast 3 : Vec Nat 0) = 17 := rfl

private def sources : Fin 3 → Sum (Fin 1) (Fin 3) :=
  fun i => if i.val == 1 then .inr 2 else .inl 0

example : Vec.reduce (fun a b => 10 * a + b) 0
    (Vec.shuffle sources (Vec.broadcast 8) digits) = 838 := by decide +kernel
