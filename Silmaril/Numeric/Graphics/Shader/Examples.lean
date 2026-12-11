module

import Silmaril.Numeric.Graphics.Shader.Thms

open Silmaril.Numeric.Graphics.Shader

example : VecType (.wgsl false false) .four .f32 rfl = vec4f := rfl
example : MatType .gl460 .two .three .f32 rfl = mat2x3f := rfl
example : Profile.matrix .gl460 .f16 = false := rfl
example : Profile.vector (.wgsl true true) .f64 = false := rfl
example : Profile.matrix (.wgsl false true) .f16 = false := rfl
example : Profile.matrix (.wgsl true false) .f16 = true := rfl
example : Profile.matrix .gl460 .i32 = false := rfl

private def a : Mat 2 3 ℤ := ![![1, 2, 3], ![4, 5, 6]]

example : a 1 2 = 6 ∧ transpose a 2 1 = 6 := by decide
example : mulVec a ![2, -1] 2 = 0 := by decide +kernel
example : vecMul ![2, 1, 0] a 1 = 13 := by decide +kernel
example : product (transpose a) a 0 1 = 32 := by decide +kernel

private def assign (p : Profile) (s : Fin 2 → Fin 3) :=
  write? (a := .three) (b := .two) p ![10, 20, 30] s ![20, 10]

example : swizzle ![10, 20, 30] ![2, 2] 1 = 30 := by decide
example : (assign .gl460 ![1, 1]).isNone := by decide +kernel
example : (assign (.wgsl false false) ![0, 1]).isNone := by decide +kernel
example : (assign (.wgsl false true) ![0, 1]).map (fun v => (v 0, v 1, v 2)) =
    some (20, 10, 30) := by decide +kernel

example : Buffer.wgslF.vecSize .three = 12 ∧ Buffer.wgslF.vecAlign .three = 16 := by decide
example : Buffer.wgslF.offset (c := .two) (r := .three) 1 2 = 24 ∧
    Buffer.wgslF.matSize .two .three = 32 := by decide
example : Buffer.std140f.matSize .three .two = 48 ∧
    Buffer.std430f.matSize .three .two = 24 ∧
    Buffer.wgslF.matSize .three .two = 24 := by decide
example : Buffer.wgslH.stride .three = 8 ∧ Buffer.std140d.stride .three = 32 := by decide
