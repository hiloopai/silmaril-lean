module

import Silmaril.Machine.VectorMath.Horizontal.Thms

open Silmaril.Machine.VectorMath

example : Neon.ext (e := .e32) ⟨3, by decide⟩ (fun _ => 5)
    (fun i => BitVec.ofNat _ i.val) ⟨2, by decide⟩ = 1 := by decide
example : Neon.sum (e := .e8) (fun _ => 16) = 0 := by decide

private def sve : Sve.Shape := ⟨3, by decide, .e32⟩
example : Sve.rev (s := sve) (fun i => BitVec.ofNat _ i.val) ⟨0, by decide⟩ = 11 := by decide
example : Sve.uaddv (s := sve) (fun i => i.val < 2) (fun _ => -1) = 8589934590 := by decide

private def s : Rvv.Shape := ⟨0, .e32, .m1, by decide⟩
private def c : Rvv.Control s := ⟨⟨2, by decide⟩, fun _ => true, .agnostic, .agnostic⟩
private def x : Rvv.Data s := fun i => BitVec.ofNat _ (10 + i.val)
private def gathered :=
  Rvv.vrgather c (fun _ => false) x x (fun i => BitVec.ofNat _ (3 + i.val))

example : gathered ⟨0, by decide⟩ = 13 := by decide
example : gathered ⟨1, by decide⟩ = 0 := by decide
example : Rvv.vredsum c 42 1 x = 22 := by decide
example : Rvv.vredsum { c with enabled := fun _ => false } 42 1 x = 1 := by decide
example : Rvv.vredsum { c with vl := 0 } 42 1 x = 42 := by decide
