module

import Silmaril.Machine.VectorMath.Arm.Thms

open Silmaril.Machine.VectorMath

example : Neon.add (e := .e8) (fun _ => 255) (fun _ => 1) ⟨15, by decide⟩ = 0 := by decide
example : Neon.cmeq (e := .e16) (fun _ => 7) (fun _ => 7) ⟨0, by decide⟩ = 65535 := by decide

private def shape : Sve.Shape := ⟨3, by decide, .e32⟩
private def pg : Sve.Pred shape := fun i => i.val == 11
private def x : Sve.Data shape := fun _ => 7

example : shape.lanes = 12 := by decide
example : Sve.add pg x x x ⟨11, by decide⟩ = 14 := by decide
example : Sve.add pg x x x ⟨0, by decide⟩ = 7 := by decide
example : Sve.add pg (fun _ => 0) x x ⟨0, by decide⟩ = 0 := by decide
example : Sve.cmpeq pg x x ⟨0, by decide⟩ = false := by decide
