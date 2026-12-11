module

public import Silmaril.Logic.Lem.Library.Numbers.Defs

/-! # Exact rational primitives and the HOL4 inverse of zero -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers
open Core

/-- The pinned HOL4 definitions leave certain values open. Require
data for them on HOL4 alone. -/
abbrev Profile.choice (α : Type) : Profile → Type
  | .hol .. => α
  | .isabelle => Unit

namespace Rational

abbrev ty {n} : Ty n := Scalar.atom ["Num"] "rational"
abbrev head := Scalar.head ["Num"] "rational"

@[instance_reducible] def extend (base : TypeModel) :=
  base.bind head (fun _ _ => ⟨Rat, 0⟩)

abbrev types (base : TypeModel) := Numbers.types (extend base)
abbrev Realizes (D : TypeModel) := Numbers.Realizes D ∧ D.interpret head = (extend .unit).interpret head

theorem realizes_types (base : TypeModel) : Realizes (types base) :=
  ⟨Numbers.realizes_types _, rfl⟩

theorem Realizes.eq_types {D : TypeModel} (h : Realizes D) : types D = D := by
  have same : extend D = D := congrArg TypeModel.mk (funext fun c =>
    if hc : head = c then by subst c; exact h.2.symm else TypeModel.bind_other D hc _)
  exact (congrArg Numbers.types same).trans h.1.eq_types

/-- HOL4 frac_minv at zero abstracts the inadmissible pair (0,0).
The same inverse must be used for every dividend. -/
def divide : (p : Profile) → p.choice Rat → Rat → Rat → Rat
  | .hol .., z => fun x y => if y = 0 then x * z else x / y
  | .isabelle, _ => (· / ·)

/-- Interpretation of HOL4's rat_cons_def on reduced fractions.
This printer for rationalFromFrac must never replace its source body. -/
def holCons (z : Rat) (n d : Int) : Rat :=
  if d = 0 then z else Rat.divInt (n.sign * d.sign * (n.natAbs : Int)) (d.natAbs : Int)

def operations (p : Profile) (z : p.choice Rat) (base : TypeModel) : List (Op (types base)) :=
  [⟨"Num", "rationalFromNumeral", .arr Scalar.numeral ty, fun (n : Nat) => Rat.ofInt (.ofNat n)⟩,
   ⟨"Num", "rationalFromInt", .arr Scalar.int ty, Rat.ofInt⟩,
   ⟨"Num", "rationalFromInteger", .arr Scalar.integer ty, Rat.ofInt⟩,
   ⟨"Num", "rationalDiv", binary ty, divide p z⟩,
   ⟨"Num", "rationalNumerator", .arr ty Scalar.integer, Rat.num⟩,
   ⟨"Num", "rationalDenominator", .arr ty Scalar.integer, fun (q : Rat) => Int.ofNat q.den⟩] ++
  [Scalar.Arithmetic.add, .minus, .mult].map (fun o =>
    ⟨"Num", "rational" ++ o.suffix, binary ty, o.eval (α := Rat)⟩) ++
  [Scalar.Comparison.lt, .le, .gt, .ge].map (fun o =>
    ⟨"Num", "rational" ++ o.suffix, comparison ty, o.eval (α := Rat)⟩)

def catalogue (p : Profile) (z : p.choice Rat) (base : TypeModel) : Catalogue (types base) :=
  let C := Numbers.catalogue p (extend base)
  {C with opaqueNames := "rational" :: C.opaqueNames, operations := operations p z base ++ C.operations}

end Rational
end Silmaril.Logic.Lem.Library.Numbers
