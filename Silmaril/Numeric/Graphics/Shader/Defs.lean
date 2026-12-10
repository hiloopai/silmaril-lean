module

public import Silmaril.Numeric.Graphics.Shader.Layout
public import Silmaril.Numeric.Vec.Defs
public import Silmaril.Prelude.Vec3.Defs
public import Silmaril.Numeric.Ieee754.Defs

/-! # Shader values

A matrix is indexed by column, then row. Pointwise operations on functions
are componentwise. Use `product` for matrix multiplication. Shape algebra
is independent of scalar availability and host buffer layout.
-/

@[expose] public section

namespace Silmaril.Numeric.Graphics.Shader

abbrev Vec (n : Nat) (R : Type*) := Numeric.Vec R n
abbrev Mat (c r : Nat) (R : Type*) := Fin c → Vec r R
abbrev Mat3 (R : Type*) := Mat 3 3 R

def Scalar.carrier : Scalar → Type
  | .bool => Bool
  | .i32 => Int32
  | .u32 => UInt32
  | .f16 => Ieee754.Binary16
  | .f32 => Ieee754.Binary32
  | .f64 => Ieee754.Binary64

abbrev VecType (p : Profile) (n : Dim) (s : Scalar) (_ : p.vector s = true) :=
  Vec n.size s.carrier

abbrev MatType (p : Profile) (c r : Dim) (s : Scalar) (_ : p.matrix s = true) :=
  Mat c.size r.size s.carrier

abbrev vec4f := Vec 4 Ieee754.Binary32
abbrev mat2x3f := Mat 2 3 Ieee754.Binary32

variable {R : Type*} {c r k n m : Nat}

def splat (x : R) : Vec n R := Numeric.Vec.broadcast x

/-- Rectangular scalar (diagonal) constructor as in GLSL. -/
def diagonal [Zero R] (x : R) : Mat c r R :=
  fun j i => if j.val = i.val then x else 0

def swizzle (v : Vec n R) (s : Fin m → Fin n) : Vec m R := Numeric.Vec.gather s v

/-- Simultaneous replacement. The right-hand side is an independent value. -/
def write (v : Vec n R) (s : Fin m → Fin n) (_ : Function.Injective s)
    (w : Vec m R) : Vec n R := fun j =>
  match (List.finRange m).find? (fun i => decide (s i = j)) with
  | some i => w i
  | none => v j

/-- Profile check for a multi-component assignment to a writable vector. -/
def write? (p : Profile) {a b : Dim} (v : Vec a.size R) (s : Fin b.size → Fin a.size)
    (w : Vec b.size R) : Option (Vec a.size R) :=
  if h : p.multiWrite = true ∧ Function.Injective s then some (write v s h.2 w) else none

def transpose (A : Mat c r R) : Mat r c R := fun i j => A j i

/-- Convert to Mathlib's row-first convention. -/
def rows (A : Mat c r R) : Matrix (Fin r) (Fin c) R := Matrix.of (transpose A)

variable [AddCommMonoid R] [Mul R]

def mulVec (A : Mat c r R) (v : Vec c R) : Vec r R := fun i => dotProduct (rows A i) v

def vecMul (v : Vec r R) (A : Mat c r R) : Vec c R := fun j => dotProduct v (A j)

/-- Each column of the right operand is a separate matrix-vector product. -/
def product (A : Mat k r R) (B : Mat c k R) : Mat c r R := fun j => mulVec A (B j)

end Silmaril.Numeric.Graphics.Shader
