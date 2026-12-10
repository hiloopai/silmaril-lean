module

/-! # Shader profile gates and column-major floating buffer layouts -/

@[expose] public section

namespace Silmaril.Numeric.Graphics.Shader

inductive Dim where
  | two | three | four
  deriving DecidableEq

abbrev Dim.size : Dim → Nat
  | .two => 2
  | .three => 3
  | .four => 4

inductive Scalar where
  | bool | i32 | u32 | f16 | f32 | f64
  deriving DecidableEq

inductive Profile where
  | gl460
  | wgsl (f16 swizzleAssignment : Bool)
  deriving DecidableEq

def Profile.vector : Profile → Scalar → Bool
  | .gl460, .f16 => false
  | .wgsl enabled _, .f16 => enabled
  | .wgsl .., .f64 => false
  | _, _ => true

def Profile.matrix (p : Profile) : Scalar → Bool
  | .f16 => p.vector .f16
  | .f32 => true
  | .f64 => p.vector .f64
  | _ => false

def Profile.multiWrite : Profile → Bool
  | .gl460 => true
  | .wgsl _ enabled => enabled

/-- The supported pairs of block layout and floating scalar. WGSL uses
natural storage layout. The half-precision case assumes enabled f16. -/
inductive Buffer where
  | std140f | std140d | std430f | std430d | wgslF | wgslH
  deriving DecidableEq

namespace Buffer

def scalar : Buffer → Scalar
  | .std140d | .std430d => .f64
  | .wgslH => .f16
  | _ => .f32

def profile : Buffer → Profile
  | .wgslH => .wgsl true false
  | .wgslF => .wgsl false false
  | _ => .gl460

def bytes : Buffer → Nat
  | .wgslH => 2
  | .std140d | .std430d => 8
  | _ => 4

/-- Payload excludes trailing padding. -/
def vecSize (b : Buffer) (r : Dim) : Nat := r.size * b.bytes

def vecAlign (b : Buffer) (r : Dim) : Nat :=
  (if r = .two then 2 else 4) * b.bytes

/-- Alignment of an array of columns, also the matrix alignment. -/
def matAlign (b : Buffer) (r : Dim) : Nat :=
  match b with
  | .std140f | .std140d => max 16 (b.vecAlign r)
  | _ => b.vecAlign r

/-- For these shapes the rounded column size equals the matrix alignment. -/
def stride (b : Buffer) (r : Dim) : Nat := b.matAlign r

def matSize (b : Buffer) (c r : Dim) : Nat := c.size * b.stride r

def offset (b : Buffer) {c r : Dim} (j : Fin c.size) (i : Fin r.size) : Nat :=
  j.val * b.stride r + i.val * b.bytes

end Buffer

end Silmaril.Numeric.Graphics.Shader
