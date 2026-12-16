module

/-! # Interface for intrinsically typed SSA block quotations -/

@[expose] public section

namespace Silmaril.SSA.BlockSyntax

universe u v w

/-- The object language supplies its own intrinsic references and code.
The first element of a context has index zero. No evaluator is required. -/
structure Backend where
  Ty : Type u
  Ref : List Ty → Ty → Type v
  Code : List Ty → Ty → Type w
  first {Γ A} : Ref (A :: Γ) A
  older {Γ A B} : Ref Γ A → Ref (B :: Γ) A
  yield {Γ A} : Ref Γ A → Code Γ A

/-- An operation with its operands and regions supplied takes the
rest of the block. Its results extend the scope in written order. -/
abbrev Backend.Op (b : Backend) (Γ results : List b.Ty) (R : b.Ty) :=
  b.Code (results ++ Γ) R → b.Code Γ R

end Silmaril.SSA.BlockSyntax
