module

public import Silmaril.Numeric.Expansion.Predicate.Defs

/-! # Translated polynomial plans and adaptive packed geometry -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Geometry

open Ieee754

structure Point2 (α : Type) where
  x : α
  y : α
  deriving Repr, DecidableEq

structure Point3 (α : Type) where
  x : α
  y : α
  z : α
  deriving Repr, DecidableEq

/-- Row order is argument order. The last point is the translation origin. -/
inductive Query (α : Type) where
  | orient3d (a b c d : Point3 α)
  | incircle (a b c d : Point2 α)
  | insphere (a b c d e : Point3 α)
  deriving Repr, DecidableEq

variable {α β : Type}

def Query.degree : Query α → ℕ
  | .orient3d .. => 3
  | .incircle .. => 4
  | .insphere .. => 5

/-- Number of signed monomials before expanding translated coordinates. -/
def Query.terms : Query α → ℕ
  | .orient3d .. => 6
  | .incircle .. => 12
  | .insphere .. => 72

def Query.filterBits : Query α → ℕ
  | .orient3d .. => 96
  | .incircle .. => 128
  | .insphere .. => 162

def Query.coords : Query α → List α
  | .orient3d a b c d => [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z, d.x, d.y, d.z]
  | .incircle a b c d => [a.x, a.y, b.x, b.y, c.x, c.y, d.x, d.y]
  | .insphere a b c d e =>
    [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z, d.x, d.y, d.z, e.x, e.y, e.z]

def Point2.map (f : α → β) (p : Point2 α) : Point2 β := ⟨f p.x, f p.y⟩
def Point3.map (f : α → β) (p : Point3 α) : Point3 β := ⟨f p.x, f p.y, f p.z⟩

def Query.map (f : α → β) : Query α → Query β
  | .orient3d a b c d => .orient3d (a.map f) (b.map f) (c.map f) (d.map f)
  | .incircle a b c d => .incircle (a.map f) (b.map f) (c.map f) (d.map f)
  | .insphere a b c d e => .insphere (a.map f) (b.map f) (c.map f) (d.map f) (e.map f)

/-- The same straight-line plan runs on exact scalars, enclosures or partial expansions. -/
structure Arithmetic (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

namespace Arithmetic

def scalar (α : Type) [Add α] [Sub α] [Mul α] : Arithmetic α :=
  ⟨(· + ·), (· - ·), (· * ·)⟩

variable (t : Arithmetic α)

def delta2 (a b : Point2 α) : Point2 α := ⟨t.sub a.x b.x, t.sub a.y b.y⟩
def delta3 (a b : Point3 α) : Point3 α := ⟨t.sub a.x b.x, t.sub a.y b.y, t.sub a.z b.z⟩

def cross (x y u v : α) : α := t.sub (t.mul x v) (t.mul y u)
def lift2 (x y : α) : α := t.add (t.mul x x) (t.mul y y)
def lift3 (p : Point3 α) : α := t.add (t.lift2 p.x p.y) (t.mul p.z p.z)

/-- Third-column cofactor expansion with precomputed two-by-two minors. -/
def triple (a b c ab ac bc : α) : α :=
  t.add (t.sub (t.mul a bc) (t.mul b ac)) (t.mul c ab)

def eval : Query α → α
  | .orient3d a b c d =>
    let a := t.delta3 a d
    let b := t.delta3 b d
    let c := t.delta3 c d
    t.triple a.z b.z c.z
      (t.cross a.x a.y b.x b.y) (t.cross a.x a.y c.x c.y) (t.cross b.x b.y c.x c.y)
  | .incircle a b c d =>
    let a := t.delta2 a d
    let b := t.delta2 b d
    let c := t.delta2 c d
    t.triple (t.lift2 a.x a.y) (t.lift2 b.x b.y) (t.lift2 c.x c.y)
      (t.cross a.x a.y b.x b.y) (t.cross a.x a.y c.x c.y) (t.cross b.x b.y c.x c.y)
  | .insphere a b c d e =>
    let a := t.delta3 a e
    let b := t.delta3 b e
    let c := t.delta3 c e
    let d := t.delta3 d e
    let ab := t.cross a.x a.y b.x b.y
    let ac := t.cross a.x a.y c.x c.y
    let ad := t.cross a.x a.y d.x d.y
    let bc := t.cross b.x b.y c.x c.y
    let bd := t.cross b.x b.y d.x d.y
    let cd := t.cross c.x c.y d.x d.y
    let abc := t.triple a.z b.z c.z ab ac bc
    let abd := t.triple a.z b.z d.z ab ad bd
    let acd := t.triple a.z c.z d.z ac ad cd
    let bcd := t.triple b.z c.z d.z bc bd cd
    t.add (t.sub (t.mul (t.lift3 d) abc) (t.mul (t.lift3 c) abd))
          (t.sub (t.mul (t.lift3 b) acd) (t.mul (t.lift3 a) bcd))

/-- Degree-indexed preservation laws. No associativity or distributivity is required. -/
structure Preserves (u : Arithmetic β) (R : ℕ → α → β → Prop) : Prop where
  add : ∀ {i x y X Y}, R i x X → R i y Y → R i (t.add x y) (u.add X Y)
  sub : ∀ {i x y X Y}, R i x X → R i y Y → R i (t.sub x y) (u.sub X Y)
  mul : ∀ {i j x y X Y}, R i x X → R j y Y → R (i + j) (t.mul x y) (u.mul X Y)

end Arithmetic

def polynomial (q : Query ℚ) : ℚ := (Arithmetic.scalar ℚ).eval q

def sign [Zero α] [LT α] [DecidableLT α] (v : α) : Ordering :=
  if v < 0 then .lt else if 0 < v then .gt else .eq

abbrev Ball := Predicate.Estimate

/-- Closed balls in integer units. Product error includes the simultaneous perturbation. -/
def balls : Arithmetic Ball where
  add a b := ⟨a.center + b.center, a.radius + b.radius⟩
  sub a b := ⟨a.center - b.center, a.radius + b.radius⟩
  mul a b := ⟨a.center * b.center,
    |a.center| * b.radius + a.radius * |b.center| + a.radius * b.radius⟩

def Contains (a : Ball) (v : ℚ) : Prop := |v - (a.center : ℚ)| ≤ a.radius

variable {F : Std.Interchange}

abbrev Packed (F : Std.Interchange) := Query (Binary F)

def Finite (q : Packed F) : Prop := ∀ x ∈ q.coords, Filter.Finite x
instance (q : Packed F) : Decidable (Finite q) := by unfold Finite; infer_instance

def determinant (q : Packed F) : ℚ := polynomial (q.map Filter.value)

/-- One shift across all axes preserves Euclidean lifts. -/
def commonShift (q : Packed F) : ℕ :=
  (q.coords.map Filter.shift).foldr max 0 + (F.t + 1 - 29)

/-- Doubling the rounded center represents half-unit error with integer radius one. -/
def estimate (q : Packed F) : Ball :=
  let d := commonShift q
  balls.eval (q.map fun x => ⟨2 * Filter.rounded x d, 1⟩)

def gridDet (q : Packed F) : ℤ := (Arithmetic.scalar ℤ).eval (q.map Filter.index)

/-- The final branch alone constructs full least-quantum indices. -/
def decideWith (refine : Packed F → Option Ordering) (q : Packed F) : Option Predicate.Answer :=
  if Finite q then
    match (estimate q).sign? with
    | some s => some ⟨s, .filter⟩
    | none =>
      match refine q with
      | some s => some ⟨s, .refinement⟩
      | none => some ⟨sign (gridDet q), .exact⟩
  else none

def decideGrid (q : Packed F) : Option Predicate.Answer := decideWith (fun _ => none) q

end Silmaril.Numeric.Expansion.Geometry
