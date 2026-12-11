module

public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Defs

/-! # Quantified Lem schemes and instance heads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

inductive RangeSyntax (ts : Array Token) : Nat → RangeConstraint → Nat → Prop where
  | fixed {i j k x y} : LengthSyntax (At ts) .sum i x j → SymbolAt ts j "=" →
      LengthSyntax (At ts) .sum (j+1) y k → RangeSyntax ts i (.fixed x y) k
  | bounded {i j k x y} : LengthSyntax (At ts) .sum i x j → SymbolAt ts j ">=" →
      LengthSyntax (At ts) .sum (j+1) y k → RangeSyntax ts i (.bounded x y) k

inductive ClassSyntax (ts : Array Token) (inst : Bool) : Nat → Path × Param → Nat → Prop where
  | cls {i j k p x} : PathSyntax ts i p j → ParamSyntax ts j x k →
      (inst = true → ∃ v, x = .ty v) → ClassSyntax ts inst i (p,x) k

/-- A class constraint followed by one of its three separators takes
precedence over an unconstrained type application after `forall … .`. -/
def ClassPrefix (ts : Array Token) (i : Nat) : Prop :=
  ∃ x j, ClassSyntax ts false i x j ∧ (SymbolAt ts j "," ∨ SymbolAt ts j ";" ∨ SymbolAt ts j "=>")

inductive ConstraintsSyntax (ts : Array Token) : Bool → Nat → List (Path × Param) →
    List RangeConstraint → Nat → Prop where
  | bare {inst i} : ¬ ClassPrefix ts i → ConstraintsSyntax ts inst i [] [] i
  | classes {inst i j cs} : Separated ts "," (ClassSyntax ts inst) i cs j → SymbolAt ts j "=>" →
      ConstraintsSyntax ts inst i cs [] (j+1)
  | ranges {i j rs} : Separated ts "," (RangeSyntax ts) i rs j → SymbolAt ts j "=>" →
      ConstraintsSyntax ts false i [] rs (j+1)
  | both {i j k cs rs} : Separated ts "," (ClassSyntax ts false) i cs j → SymbolAt ts j ";" →
      Separated ts "," (RangeSyntax ts) (j+1) rs k → SymbolAt ts k "=>" →
      ConstraintsSyntax ts false i cs rs (k+1)

inductive QuantSyntax (ts : Array Token) (inst : Bool) : Nat → Option Quantification → Nat → Prop where
  | none {i} : QuantSyntax ts inst i none i
  | explicit {i j k ps cs rs} : SymbolAt ts i "forall" → Series Eq (ParamSyntax ts) (i+1) ps j →
      SymbolAt ts j "." → ConstraintsSyntax ts inst (j+1) cs rs k → QuantSyntax ts inst i (some ⟨ps,cs,rs⟩) k

inductive SchemeSyntax (ts : Array Token) : Nat → Scheme → Nat → Prop where
  | body {i j k q t} : QuantSyntax ts false i q j → TypeSyntax ts .ty j t k → SchemeSyntax ts i ⟨q,t⟩ k

inductive InstanceArgSyntax (ts : Array Token) : Nat → Ty → Nat → Prop where
  | ty {i j x} : TypeSyntax ts .ty i x j → InstanceArgSyntax ts i x j
  | length {i j x} : LengthSyntax (At ts) .sum i x j → InstanceArgSyntax ts i ⟨x.span,.length x⟩ j

end Silmaril.Logic.Lem.Surface.Parser
