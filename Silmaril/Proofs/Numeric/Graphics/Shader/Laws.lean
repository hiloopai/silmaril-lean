module

public import Silmaril.Numeric.Graphics.Shader.Defs

public section

namespace Silmaril.Proofs.Numeric.Graphics.Shader

open Silmaril.Numeric.Graphics.Shader

variable {R : Type*} {n m : Nat}

theorem swizzle_write (v : Vec n R) (s : Fin m → Fin n) (h : Function.Injective s)
    (w : Vec m R) : swizzle (write v s h w) s = w := by
  funext i
  unfold swizzle Silmaril.Numeric.Vec.gather write
  cases e : (List.finRange m).find? (fun k => decide (s k = s i)) with
  | some k =>
    have he := List.find?_some e
    have hk : s k = s i := of_decide_eq_true he
    simp [h hk]
  | none =>
    have hn := List.find?_eq_none.mp e i (List.mem_finRange i)
    simp at hn

theorem write_outside (v : Vec n R) (s : Fin m → Fin n) (h : Function.Injective s)
    (w : Vec m R) (j : Fin n) (hj : ∀ i, s i ≠ j) : write v s h w j = v j := by
  have e : (List.finRange m).find? (fun i => decide (s i = j)) = none := by
    simp [hj]
  simp [write, e]

end Silmaril.Proofs.Numeric.Graphics.Shader
