module

public import Silmaril.Languages.Python.Source.Syntax.Defs
public import Silmaril.Languages.Python.Core.Binary64.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions

open Silmaril.Numeric.Ieee754 (F64)

/-- Recognize a decimal token with at most one source unary sign. -/
def decimalCallLiteral? : Source.Expr → Option (Bool × Nat × Int)
  | .floatDecimal coefficient exponent | .unary .positive (.floatDecimal coefficient exponent) =>
    some (false, coefficient, exponent)
  | .unary .negative (.floatDecimal coefficient exponent) => some (true, coefficient, exponent)
  | _ => none

inductive DecimalCallLiteral (source : Source.Expr) (value : F64.Finite) : Prop where
  | rounded {negative coefficient exponent}
      (shape : decimalCallLiteral? source = some (negative, coefficient, exponent))
      (result : Core.Binary64.ofDecimal? negative coefficient exponent = some value)

def lowerDecimalCallLiteral? (source : Source.Expr) : Option {value // DecimalCallLiteral source value} :=
  match shape : decimalCallLiteral? source with
  | some (negative, coefficient, exponent) =>
    match rounded : Core.Binary64.ofDecimal? negative coefficient exponent with
    | some value => some ⟨value, .rounded shape rounded⟩
    | none => none
  | none => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions
