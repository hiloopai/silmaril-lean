module

import Silmaril.Numeric.Vec.Group.Thms
import Silmaril.Numeric.Vec.Word.Thms

open Silmaril.Numeric

private def bytes : Vec (BitVec 8) 4 := fun i => BitVec.ofNat 8 (254 + i.val)

example : Vec.Word.add bytes (Vec.broadcast 1) 1 = 0#8 ∧
    Vec.Word.slt bytes (Vec.broadcast 0) 1 = true ∧
    Vec.Word.ult bytes (Vec.broadcast 0) 1 = false := by decide +kernel

example : Vec.Word.resizeUnsigned 16 bytes 0 = 254#16 ∧
    Vec.Word.resizeSigned 16 bytes 0 = 65534#16 ∧
    Vec.Word.resizeSigned 4 bytes 0 = 14#4 := by decide +kernel

-- Reverse the source groups, and reverse the sublanes only in source group zero.
private def pairs : Vec (Vec (BitVec 8) 2) 2 := Vec.group bytes
private def output : Vec Nat 2 :=
  Vec.map (Vec.reduce (fun a (b : BitVec 8) => 256 * a + b.toNat) 0)
    (Vec.gather Fin.rev (Vec.mapIdx (fun i v => if i.val == 0 then Vec.gather Fin.rev v else v) pairs))

example : output 0 = 0x0001 ∧ output 1 = 0xFFFE := by decide +kernel

example (x : Vec (Vec Nat 0) 3) : Vec.group (Vec.flatten x) = x := Vec.group_flatten x
