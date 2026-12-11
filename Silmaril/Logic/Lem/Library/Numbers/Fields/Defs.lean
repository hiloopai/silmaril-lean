module

public import Silmaril.Logic.Lem.Library.Numbers.Rational
public import Mathlib.Analysis.Real.Sqrt

/-! # Mathematical real primitives for the two Lem prover profiles -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Fields
open Core

/-- Compute the integer observation using the shared natural square root.
For a magnitude n+1 the ceiling of its root is one plus the floor
root of n. This function has no installation rule. -/
def integerRoot (p : Profile) (neg : p.choice Int) : Int → Int
  | .ofNat n => n.sqrt
  | .negSucc n => match p, neg with
    | .isabelle, _ => .negSucc n.sqrt
    | .hol .., k => k

noncomputable section

/-- The only observation of the HOL4 empty real choice by integerSqrt. -/
def negativeValue (p : Profile) (empty : p.choice ℝ) : p.choice Int :=
  match p, empty with
  | .isabelle, _ => ()
  | .hol .., x => ⌊(x : ℝ)⌋

abbrev ty {n} : Ty n := Scalar.atom ["Num"] "real"
abbrev head := Scalar.head ["Num"] "real"

@[instance_reducible] def extend (base : TypeModel) := base.bind head (fun _ _ => ⟨ℝ, 0⟩)
abbrev types (base : TypeModel) := Rational.types (extend base)
abbrev Realizes (D : TypeModel) := Rational.Realizes D ∧ D.interpret head = (extend .unit).interpret head

theorem realizes_types (base : TypeModel) : Realizes (types base) :=
  ⟨Rational.realizes_types _, rfl⟩

theorem Realizes.eq_types {D : TypeModel} (h : Realizes D) : types D = D := by
  have same : extend D = D := congrArg TypeModel.mk (funext fun c =>
    if hc : head = c then by subst c; exact h.2.symm else TypeModel.bind_other D hc _)
  exact (congrArg Rational.types same).trans h.1.eq_types

/-- HOL4's Hilbert choice has the empty predicate at every negative
input. Isabelle extends the positive square root by odd symmetry. -/
def sqrt : (p : Profile) → p.choice ℝ → ℝ → ℝ
  | .hol .., empty => fun x => if x < 0 then empty else Real.sqrt x
  | .isabelle, _ => fun x => if x < 0 then -Real.sqrt (-x) else Real.sqrt x

def operations (p : Profile) (empty : p.choice ℝ) (base : TypeModel) : List (Op (types base)) :=
  [⟨"Num", "realFromNumeral", .arr Scalar.numeral ty, fun (n : Nat) => (n : ℝ)⟩,
   ⟨"Num", "realFromInteger", .arr Scalar.integer ty, fun (i : Int) => (i : ℝ)⟩,
   ⟨"Num", "realDiv", binary ty, fun (x y : ℝ) => x / y⟩,
   ⟨"Num", "realSqrt", .arr ty ty, sqrt p empty⟩,
   ⟨"Num", "realFloor", .arr ty Scalar.integer, fun (x : ℝ) => ⌊x⌋⟩,
   ⟨"Num", "realCeiling", .arr ty Scalar.integer, fun (x : ℝ) => ⌈x⌉⟩] ++
  [Scalar.Arithmetic.add, .minus, .mult].map (fun o =>
    ⟨"Num", "real" ++ o.suffix, binary ty, o.eval (α := ℝ)⟩) ++
  [Scalar.Comparison.lt, .le, .gt, .ge].map (fun o =>
    ⟨"Num", "real" ++ o.suffix, comparison ty, o.eval (α := ℝ)⟩)

def catalogue (p : Profile) (invZero : p.choice Rat) (empty : p.choice ℝ)
    (base : TypeModel) : Catalogue (types base) :=
  let C := Rational.catalogue p invZero (extend base)
  {C with opaqueNames := "real" :: C.opaqueNames, operations := operations p empty base ++ C.operations}

end
end Silmaril.Logic.Lem.Library.Numbers.Fields
