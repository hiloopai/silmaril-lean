module

import Silmaril.Machine.VectorMath.RVV.Thms

open Silmaril.Machine.VectorMath.Rvv

private def shape : Shape := ⟨1, .e16, .mf4, by decide⟩
private def c : Control shape := ⟨⟨2, by decide⟩, fun i => i.val != 1, .undisturbed, .agnostic⟩
private def run (cfg : Control shape) : Data shape :=
  vadd cfg (fun i => i.val != 3) (fun _ => 7) (fun _ => 65535) (fun _ => 2)

example : shape.vlmax = 4 := by decide
example : run c ⟨0, by decide⟩ = 1 := by decide
example : run c ⟨1, by decide⟩ = 7 := by decide
example : run c ⟨2, by decide⟩ = 65535 := by decide
example : run c ⟨3, by decide⟩ = 7 := by decide
example : run { c with vl := 0 } ⟨2, by decide⟩ = 7 := by decide
example : run { c with masked := .agnostic } ⟨1, by decide⟩ = 65535 := by decide

-- A tail comparison can clear an old true bit even with vta = 0.
example : CompareResult { c with tail := .undisturbed } (fun _ => true)
    (fun _ => false) (fun i => i.val == 1) := by
  unfold CompareResult
  decide
