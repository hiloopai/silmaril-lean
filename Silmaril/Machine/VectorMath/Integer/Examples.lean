module

import Silmaril.Machine.VectorMath.Integer.Thms

open Silmaril.Machine.VectorMath

example : Neon.mla (e := .e8) (by decide) (fun _ => 1)
    (fun _ => 128) (fun _ => 2) ⟨15, by decide⟩ = 1 := by decide
example : Neon.qcAfterUqadd (e := .e64) false (fun _ => -1) (fun _ => 1) = true := by decide
example : Neon.binary (e := .e8) .xor (fun _ => 0xAA) (fun _ => 0x55)
    ⟨0, by decide⟩ = 255 := by decide

private def s : Rvv.Shape := ⟨0, .e8, .mf4, by decide⟩
private def c : Rvv.Control s := ⟨⟨2, by decide⟩, fun i => i.val != 1, .agnostic, .agnostic⟩
private def x : Rvv.Data s := fun i => if i.val = 0 then 254 else 255
private def y : Rvv.Data s := fun _ => 1

-- Inactive overflow and a result exactly at the maximum raise no saturation flag.
example : Rvv.vxsatAfterVsaddu c false x y = false := by decide
example : Rvv.vxsatAfterVsaddu c true x y = true := by decide
example : Rvv.vxsatAfterVsaddu { c with enabled := fun _ => true } false x y = true := by decide
example : Rvv.vsaddu c (fun _ => true) x x x ⟨0, by decide⟩ = 255 := by decide

-- The untruncated sum 509 gives a tie at 254.5.
private def avg (m : Rvv.Vxrm) :=
  Rvv.vaaddu c (fun _ => false) m x x (fun _ => 255) ⟨0, by decide⟩

example : [avg .rnu, avg .rne, avg .rdn, avg .rod] = [255, 254, 254, 255] := by decide
example : Rvv.Vxrm.rne.half 507 = 254 ∧ Rvv.Vxrm.rod.half 507 = 253 := by decide
