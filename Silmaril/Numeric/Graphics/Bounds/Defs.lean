module

public import Silmaril.Numeric.Graphics.Rotation.Defs
public import Silmaril.Numeric.Approx.Ball.Binary.Defs
public import Silmaril.Numeric.Vec.IEEE.Defs
public import Mathlib.Analysis.Quaternion

/-! # Validated binary reference operations and Euclidean quaternion balls -/

@[expose] public section

namespace Silmaril.Numeric.Graphics.Bounds

open Shader Approx Ieee754

abbrev Stored (F : Std.Interchange) := Ball (Binary F) (Binary F)

variable {F : Std.Interchange} {n c r : Nat}

/-- Reject the entire result when any coordinate fails. -/
def collect? {α : Type*} (f : Shader.Vec n (Option α)) : Option (Shader.Vec n α) :=
  if h : ∀ i, (f i).isSome then some (fun i => (f i).get (h i)) else none

def read? (v : Shader.Vec n (Binary F)) : Option (Shader.Vec n ℚ) :=
  collect? fun i => ((Ball.mk (v i) (0 : ℚ)).toRat?).map (·.center)

/-- Retain supplied binary centers and enclose the input balls after recentering. -/
def store? (v : Shader.Vec n (Ball ℚ ℚ)) (centers : Shader.Vec n (Binary F)) : Option (Shader.Vec n (Stored F)) :=
  collect? fun i => (v i).withBinaryRadius? F (centers i)

/-- One nearest-even rounding per output component, with upward-rounded error. -/
def round? (F : Std.Interchange) (v : Shader.Vec n ℚ) : Option (Shader.Vec n (Stored F)) :=
  store? (fun i => ⟨v i, 0⟩) (fun i => (Binary.ofRatWith .nearestTiesToEven (v i)).value)

def readQuat? (v : Shader.Vec 4 (Binary F)) : Option (Quaternion ℚ) :=
  (read? v).map (Quaternion.equivTuple ℚ).symm

def multiply? (a b : Shader.Vec 4 (Binary F)) : Option (Shader.Vec 4 (Stored F)) := do
  let p ← readQuat? a
  let q ← readQuat? b
  round? F (Quaternion.equivTuple ℚ (p * q))

def inverse? (a : Shader.Vec 4 (Binary F)) : Option (Shader.Vec 4 (Stored F)) := do
  let p ← readQuat? a
  let q ← Rotation.inverse? p
  round? F (Quaternion.equivTuple ℚ q)

def rotate? (a : Shader.Vec 4 (Binary F)) (v : Vec3 (Binary F)) : Option (Vec3 (Stored F)) := do
  let q ← readQuat? a
  let x ← read? v
  let y ← Rotation.rotate? q x
  round? F y

def toMat3? (a : Shader.Vec 4 (Binary F)) : Option (Mat3 (Stored F)) := do
  let q ← readQuat? a
  if Quaternion.normSq q = 1 then collect? (fun j => round? F (Rotation.toMat3 q j))
  else none

/-- A restricted evaluation order. Start at +0 and round each multiply and add
separately in increasing column order. No fusion, flags or reassociation. -/
def orderedMulVec (A : Mat c r (Binary F)) (v : Shader.Vec c (Binary F)) : Shader.Vec r (Binary F) :=
  fun i =>
    let terms := Numeric.Vec.IEEE.mul .nearestTiesToEven (fun j => A j i) v
    Numeric.Vec.reduce (· + ·) 0 (Numeric.Vec.IEEE.values terms)

/-- Certify the displacement of the ordered result from the exact dot products. -/
def mulVec? (A : Mat c r (Binary F)) (v : Shader.Vec c (Binary F)) : Option (Shader.Vec r (Stored F)) := do
  let M ← collect? (fun j => read? (A j))
  let x ← read? v
  store? (fun i => ⟨Shader.mulVec M x i, 0⟩) (orderedMulVec A v)

abbrev QBall := Ball (Quaternion ℝ) ℝ

/-- Propagate perturbations through both occurrences of q in the sandwich. -/
noncomputable def actionBall (q v : QBall) : QBall :=
  (q.mul v).mul (q.map star 1)

/-- Use only when the input ball stays strictly away from zero. -/
noncomputable def inverseBall (q : QBall) : QBall :=
  ⟨q.center⁻¹, (‖q.center‖ - q.radius)⁻¹ * q.radius * ‖q.center‖⁻¹⟩

def realQuat (q : Quaternion ℚ) : Quaternion ℝ :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

/-- Euclidean bound for a box of four scalar balls in (w, x, y, z) order. -/
noncomputable def componentBall (b : Shader.Vec 4 (Ball ℚ ℚ)) : QBall :=
  ⟨(Quaternion.equivTuple ℝ).symm (fun i => (b i).center),
    ‖(Quaternion.equivTuple ℝ).symm (fun i => (b i).radius)‖⟩

def readBalls? (b : Shader.Vec n (Stored F)) : Option (Shader.Vec n (Ball ℚ ℚ)) :=
  collect? fun i => (b i).toRat?

/-- Check the inverse-ball hypothesis without computing square roots. -/
def separated (b : Shader.Vec 4 (Ball ℚ ℚ)) : Bool :=
  let q := (Quaternion.equivTuple ℚ).symm (fun i => (b i).center)
  let r := (Quaternion.equivTuple ℚ).symm (fun i => (b i).radius)
  decide (Quaternion.normSq r < Quaternion.normSq q)

end Silmaril.Numeric.Graphics.Bounds
