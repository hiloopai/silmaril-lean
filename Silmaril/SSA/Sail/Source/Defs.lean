module

public import Silmaril.SSA.Sail.Defs

/-!
# Sail source typing for nonempty vectors

The March 2017 manual (§§4.1–4.4, 4.6) distinguishes numeric, order and
type arguments. Here each has its own grammar. Only numeric parameters vary.
See [the source guide](../../../../docs/projects/sail-source.md) for the
version boundary, constraints and relation to the pure LambdaSSA dialect.
-/

@[expose] public section

namespace Silmaril.Sail.Source

open Silmaril.Sail.BitVec (Width)

variable {k : Nat}

/-- Assignment to the numeric parameters, separate from the term context.
The manual's kind `Nat` includes signed arithmetic (§4.2.3, footnote 14). -/
abbrev Valuation (k : Nat) := Fin k → Int

/-- Well-scoped expressions of numeric kind. Term variables cannot occur here. -/
inductive NExp (k : Nat) where
  | lit (n : Int)
  | var (i : Fin k)
  | add (a b : NExp k)
  | sub (a b : NExp k)
  | mul (a b : NExp k)

def NExp.eval (ρ : Valuation k) : NExp k → Int
  | .lit n => n
  | .var i => ρ i
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Numeric assumptions of §4.2.4. Reverse the arguments of `le` for ≥. -/
inductive Constraint (k : Nat) where
  | eq (a b : NExp k)
  | le (a b : NExp k)
  | member (i : Fin k) (values : List Int)

def Constraint.Holds (ρ : Valuation k) : Constraint k → Prop
  | .eq a b => a.eval ρ = b.eval ρ
  | .le a b => a.eval ρ ≤ b.eval ρ
  | .member i values => ρ i ∈ values

instance (ρ : Valuation k) (c : Constraint k) : Decidable (c.Holds ρ) :=
  match c with
  | .eq _ _ => inferInstanceAs (Decidable (_ = _))
  | .le _ _ => inferInstanceAs (Decidable (_ ≤ _))
  | .member _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- Universal obligation. Checking a single assignment cannot discharge it. -/
def Entails (cs : List (Constraint k)) (P : Valuation k → Prop) : Prop :=
  ∀ ρ, (∀ c ∈ cs, c.Holds ρ) → P ρ

inductive Dir where
  | inc
  | dec
  deriving DecidableEq, Repr

/-- Source labels progress from `start` in direction `dir`. -/
structure Shape where
  start : Int
  width : Width
  dir : Dir
  deriving DecidableEq, Repr

def Shape.canonical (d : Dir) (w : Width) : Shape :=
  ⟨if d = .inc then 0 else (w.val : Int) - 1, w, d⟩

/-- Signed distance from the first element, in traversal order. -/
def Shape.offset (s : Shape) (i : Int) : Int :=
  match s.dir with
  | .inc => i - s.start
  | .dec => s.start - i

abbrev Shape.Contains (s : Shape) (i : Int) : Prop :=
  0 ≤ s.offset i ∧ s.offset i < (s.width.val : Int)

abbrev Shape.SliceOK (s : Shape) (i j : Int) : Prop :=
  s.Contains i ∧ s.offset i ≤ s.offset j ∧ s.Contains j

/-- Inclusive subrange preserving its first label. Requires `SliceOK` in typing. -/
def Shape.slice (s : Shape) (i j : Int) : Shape :=
  ⟨i, ⟨(s.offset j - s.offset i).toNat + 1, Nat.succ_pos _⟩, s.dir⟩

/-- Concatenation reindexes both inputs. Typing requires a common direction. -/
def Shape.concat (s t : Shape) : Shape :=
  .canonical s.dir ⟨s.width.val + t.width.val, Nat.add_pos_left s.width.property _⟩

/-- Resolved monotypes. `atom n` is the singleton integer type. -/
inductive Ty where
  | bit
  | bool
  | atom (n : Int)
  | vector (shape : Shape) (elem : Ty)
  deriving DecidableEq, Repr

def Ty.bits (d : Dir) (w : Width) : Ty :=
  .vector (.canonical d w) .bit

/-- Source type annotations, including arbitrary vector starts and nested types. -/
inductive TyExpr (k : Nat) where
  | bit
  | bool
  | atom (n : NExp k)
  | vector (start len : NExp k) (dir : Dir) (elem : TyExpr k)

def TyExpr.bits (d : Dir) (len : NExp k) : TyExpr k :=
  .vector (if d = .inc then .lit 0 else .sub len (.lit 1)) len d .bit

/-- Untyped term syntax with de Bruijn indices. Index operands are terms. -/
inductive Expr (k : Nat) where
  | var (i : Nat)
  | bit (b : Bool)
  | bool (b : Bool)
  | int (n : Int)
  | sizeof (n : NExp k)
  | singleton (d : Dir) (x : Expr k)
  | index (v i : Expr k)
  | slice (v i j : Expr k)
  | concat (x y : Expr k)
  | ascribe (x : Expr k) (t : TyExpr k)

end Silmaril.Sail.Source
