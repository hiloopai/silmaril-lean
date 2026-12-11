module

public import Silmaril.Machine.VectorMath.Horizontal.Defs

public section
namespace Silmaril.Machine.VectorMath
open Numeric

private theorem fold_keep {α : Type} (n : Nat) (a : α) :
    Fin.foldl n (fun b _ => b) a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.foldl_succ]; exact ih

theorem Neon.ext_rotate {e : Element} (k : Fin (Neon.lanes e)) (x : Neon.Data e) :
    Neon.ext k x x = fun i => x (i + k) := by
  funext i; simp only [Neon.ext, Vec.shuffle]; split <;> rfl

theorem Sve.rev_rev {s : Sve.Shape} (x : Sve.Data s) : Sve.rev (Sve.rev x) = x := by
  funext i; simp [Sve.rev, Vec.gather]

theorem Sve.uaddv_none {s : Sve.Shape} (x : Sve.Data s) :
    Sve.uaddv (fun _ => false) x = 0 := by
  simp [Sve.uaddv, Vec.reduce, Vec.select, Vec.broadcast, fold_keep]

namespace Rvv
variable {s : Shape} (c : Control s) (ones : Mask s) (old src idx : Data s) (i : Fin s.vlmax)

theorem vrgather_hit (active : c.active i = true) (h : (idx i).toNat < s.vlmax) :
    vrgather c ones old src idx i = src ⟨(idx i).toNat, h⟩ := by
  simp [vrgather, write, active, h]

theorem vrgather_miss (active : c.active i = true) (h : s.vlmax ≤ (idx i).toNat) :
    vrgather c ones old src idx i = 0 := by
  simp [vrgather, write, active, Nat.not_lt.mpr h]

theorem vredsum_none (dst seed : BitVec s.sew.bits) (x : Data s)
    (h : ∀ j, c.active j = false) :
    vredsum c dst seed x = if c.vl.val = 0 then dst else seed := by
  simp [vredsum, Vec.reduce, Vec.select, Vec.broadcast, h, fold_keep]

theorem vredsum_full (dst seed : BitVec s.sew.bits) (x : Data s)
    (hv : c.vl.val ≠ 0) (h : ∀ j, c.active j = true) :
    vredsum c dst seed x = Vec.reduce (· + ·) seed x := by
  simp [vredsum, hv, Vec.reduce, Vec.select, h]

end Rvv
end Silmaril.Machine.VectorMath
