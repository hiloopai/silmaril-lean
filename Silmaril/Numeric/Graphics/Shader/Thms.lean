module

public import Silmaril.Numeric.Graphics.Shader.Defs
import Silmaril.Proofs.Numeric.Graphics.Shader.Laws

/-! # Shape, assignment and layout laws -/

public section

namespace Silmaril.Numeric.Graphics.Shader

variable {R : Type*} {c r k n m : Nat}

theorem swizzle_add [Add R] (u v : Vec n R) (s : Fin m → Fin n) :
    swizzle (u + v) s = swizzle u s + swizzle v s := rfl

theorem vec3_eq : Vec 3 R = Vec3 R := rfl

theorem swizzle_comp (v : Vec n R) (s : Fin m → Fin n) (t : Fin k → Fin m) :
    swizzle (swizzle v s) t = swizzle v (s ∘ t) := rfl

theorem swizzle_write (v : Vec n R) (s : Fin m → Fin n) (h : Function.Injective s)
    (w : Vec m R) : swizzle (write v s h w) s = w :=
  Proofs.Numeric.Graphics.Shader.swizzle_write v s h w

theorem write_outside (v : Vec n R) (s : Fin m → Fin n) (h : Function.Injective s)
    (w : Vec m R) (j : Fin n) (hj : ∀ i, s i ≠ j) : write v s h w j = v j :=
  Proofs.Numeric.Graphics.Shader.write_outside v s h w j hj

theorem write?_isSome (p : Profile) {a b : Dim} (v : Vec a.size R) (s : Fin b.size → Fin a.size)
    (w : Vec b.size R) :
    (write? p v s w).isSome ↔ p.multiWrite = true ∧ Function.Injective s := by
  unfold write?
  split <;> simp_all

@[simp] theorem transpose_transpose (A : Mat c r R) : transpose (transpose A) = A := rfl

theorem mulVec_three [AddCommMonoid R] [Mul R] (A : Mat 3 r R) (v : Vec3 R) (i : Fin r) :
    mulVec A v i = Vec3.dot (fun j => A j i) v := rfl

theorem rows_product [AddCommMonoid R] [Mul R] (A : Mat k r R) (B : Mat c k R) :
    rows (product A B) = rows A * rows B := rfl

theorem product_mulVec [Semiring R] (A : Mat k r R) (B : Mat c k R) (v : Vec c R) :
    mulVec (product A B) v = mulVec A (mulVec B v) :=
  (Matrix.mulVec_mulVec v (rows A) (rows B)).symm

theorem transpose_product [CommSemiring R] (A : Mat k r R) (B : Mat c k R) :
    transpose (product A B) = product (transpose B) (transpose A) :=
  congrArg (fun M : Matrix (Fin c) (Fin r) R => fun i j => M j i)
    (Matrix.transpose_mul (rows A) (rows B))

namespace Buffer

theorem available (b : Buffer) : b.profile.matrix b.scalar = true := by cases b <;> rfl

theorem column_layout (b : Buffer) (r : Dim) :
    b.vecSize r ≤ b.stride r ∧ b.stride r % b.vecAlign r = 0 ∧
    b.stride r = (b.vecSize r + b.matAlign r - 1) / b.matAlign r * b.matAlign r := by
  cases b <;> cases r <;> decide

theorem offset_bound (b : Buffer) {c r : Dim} (j : Fin c.size) (i : Fin r.size) :
    b.offset j i + b.bytes ≤ b.matSize c r := by
  cases b <;> cases r <;> simp [offset, matSize, stride, matAlign, vecAlign, bytes, Dim.size] <;> omega

theorem offset_ordered (b : Buffer) {c r : Dim} (j k : Fin c.size) (i l : Fin r.size)
    (h : j < k ∨ j = k ∧ i < l) : b.offset j i + b.bytes ≤ b.offset k l := by
  have hi := i.isLt
  cases b <;> cases r <;> simp [offset, stride, matAlign, vecAlign, bytes, Dim.size] at hi ⊢ <;> omega

end Buffer

end Silmaril.Numeric.Graphics.Shader
