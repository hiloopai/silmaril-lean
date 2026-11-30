module

public import Silmaril.Prelude.Geometry3.Defs

/-! # Exact-real S2 quadratic charts and closed dyadic cells -/

@[expose] public section

namespace Silmaril.Science.Geodesy.S2

noncomputable section

/-- In upstream face order 0 through 5. -/
inductive Face where
  | posX | posY | posZ | negX | negY | negZ
  deriving DecidableEq, Repr

def stInterval : Set ℝ := Set.Icc 0 1

def uvInterval : Set ℝ := Set.Icc (-1) 1

/-- S2's quadratic projection, on the ST interval `[0,1]`. -/
def stToUV (s : ℝ) : ℝ :=
  if 1 / 2 ≤ s then (4 * s ^ 2 - 1) / 3 else (1 - 4 * (1 - s) ^ 2) / 3

/-- The inverse quadratic projection, on the UV interval `[-1,1]`. -/
def uvToST (u : ℝ) : ℝ :=
  if 0 ≤ u then Real.sqrt (1 + 3 * u) / 2 else 1 - Real.sqrt (1 - 3 * u) / 2

/-- The S2 cube-face direction before radial normalization. -/
def faceUVToXYZ (face : Face) (u v : ℝ) : Geometry3.Point :=
  match face with
  | .posX => Vec3.mk 1 u v
  | .posY => Vec3.mk (-u) 1 v
  | .posZ => Vec3.mk (-u) (-v) 1
  | .negX => Vec3.mk (-1) (-v) (-u)
  | .negY => Vec3.mk v (-1) (-u)
  | .negZ => Vec3.mk v u (-1)

/-- Radial projection of the cube direction to a sphere of nonnegative radius. -/
def faceUVChart (radius : ℝ) (face : Face) (u v : ℝ) : Geometry3.Point :=
  let p := faceUVToXYZ face u v
  (radius / Geometry3.norm p) • p

def faceSTChart (radius : ℝ) (face : Face) (s t : ℝ) : Geometry3.Point :=
  faceUVChart radius face (stToUV s) (stToUV t)

/-- Euclidean distance of ordered pairs, used in both ST and UV coordinates. -/
def planarDistance (a b : ℝ × ℝ) : ℝ :=
  Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

inductive Edge where
  | uMin | uMax | vMin | vMax
  deriving DecidableEq, Repr

/-- Parameterize each edge by the increasing free coordinate.
For ST use endpoints 0 and 1. For UV use endpoints −1 and 1. -/
def Edge.coords (edge : Edge) (lo hi w : ℝ) : ℝ × ℝ :=
  match edge with
  | .uMin => (lo, w)
  | .uMax => (hi, w)
  | .vMin => (w, lo)
  | .vMax => (w, hi)

structure Seam where
  firstFace : Face
  firstEdge : Edge
  secondFace : Face
  secondEdge : Edge
  reversed : Bool

/-- The twelve unoriented cube edges, with both incident faces and their parameter directions. -/
def seams : Fin 12 → Seam :=
  ![⟨.posX, .uMin, .negY, .vMax, true⟩,
    ⟨.posX, .uMax, .posY, .uMin, false⟩,
    ⟨.posX, .vMin, .negZ, .vMax, false⟩,
    ⟨.posX, .vMax, .posZ, .uMin, true⟩,
    ⟨.posY, .uMax, .negX, .vMin, true⟩,
    ⟨.posY, .vMin, .negZ, .uMax, true⟩,
    ⟨.posY, .vMax, .posZ, .vMin, false⟩,
    ⟨.posZ, .uMax, .negX, .uMin, false⟩,
    ⟨.posZ, .vMax, .negY, .uMin, true⟩,
    ⟨.negX, .uMax, .negZ, .vMin, true⟩,
    ⟨.negX, .vMax, .negY, .vMin, false⟩,
    ⟨.negY, .uMax, .negZ, .uMin, false⟩]

/-- S2 v0.13.1's maximum geometric cell level. -/
def maxLevel : ℕ := 30

/-- Face and zero-based dyadic indices at the given level. -/
structure Cell where
  face : Face
  level : ℕ
  level_le : level ≤ maxLevel
  i : Fin (2 ^ level)
  j : Fin (2 ^ level)

def axisLower (level i : ℕ) : ℝ := (i : ℝ) / (2 : ℝ) ^ level

def axisUpper (level i : ℕ) : ℝ := ((i : ℝ) + 1) / (2 : ℝ) ^ level

def axisCenter (level i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) / (2 : ℝ) ^ level

def axisBounds (level i : ℕ) : Set ℝ := Set.Icc (axisLower level i) (axisUpper level i)

/-- The closed dyadic ST rectangle. -/
def Cell.stBounds (c : Cell) : Set (ℝ × ℝ) :=
  (axisBounds c.level c.i) ×ˢ (axisBounds c.level c.j)

/-- Closed UV bounds obtained by projecting the ST endpoints independently. -/
def Cell.uvBounds (c : Cell) : Set (ℝ × ℝ) :=
  Set.Icc (stToUV (axisLower c.level c.i)) (stToUV (axisUpper c.level c.i)) ×ˢ
    Set.Icc (stToUV (axisLower c.level c.j)) (stToUV (axisUpper c.level c.j))

def Cell.centerST (c : Cell) : ℝ × ℝ :=
  (axisCenter c.level c.i, axisCenter c.level c.j)

def Cell.center (c : Cell) (radius : ℝ) : Geometry3.Point :=
  faceSTChart radius c.face c.centerST.1 c.centerST.2

def Cell.footprint (c : Cell) (radius : ℝ) : Set Geometry3.Point :=
  (fun st : ℝ × ℝ => faceSTChart radius c.face st.1 st.2) '' c.stBounds

def Cell.root (face : Face) : Cell :=
  ⟨face, 0, Nat.zero_le _, 0, 0⟩

/-- A geometric child, with 0 the low half and 1 the high half on each axis. -/
def Cell.child (c : Cell) (h : c.level < maxLevel) (i j : Fin 2) : Cell where
  face := c.face
  level := c.level + 1
  level_le := h
  i := ⟨2 * c.i.val + i.val, by
    have hi := c.i.isLt
    have hb := i.isLt
    rw [Nat.pow_succ]
    omega⟩
  j := ⟨2 * c.j.val + j.val, by
    have hj := c.j.isLt
    have hb := j.isLt
    rw [Nat.pow_succ]
    omega⟩

/-- Uniform upper bound on Euclidean chord distance from a level-`level` cell center. -/
def centerChordBound (radius : ℝ) (level : ℕ) : ℝ :=
  radius * (4 / 3 * Real.sqrt 2 / (2 : ℝ) ^ level)

end

end Silmaril.Science.Geodesy.S2
