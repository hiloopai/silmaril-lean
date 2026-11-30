module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Unary.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs

/-!
# Logic of closed BLC programs

The input to a code transformer is a pair of complete binary words, quoted as
data using Mathlib's encoding of a pair of bit lists. The output is a single
closed BLC program. Its observation is full β-normalization.

For a BLC program that takes an input, the observation at a natural number is
full β-normalization of its application to the compiler's Church numeral for
that number.
-/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical

/-- A complete binary code for a closed lambda term. -/
def ValidWord (word : List Bool) : Prop :=
  ∃ term, decode word = some term ∧ Closed term

/-- Serialize the application of a program word to the literal Church numeral for `input`. -/
def applyChurch (word : List Bool) (input : Nat) : List Bool :=
  false :: true :: (word ++ encode (Compiler.churchNumeral input))

/-- The halting domain of a BLC word applied to Church numeral arguments. -/
def ChurchDomain (word : List Bool) (input : Nat) : Prop :=
  WordHalts (applyChurch word input)

/-- A predicate on valid closed words respects equality of Church-input domains. -/
def DomainExtensional (p : List Bool → Prop) : Prop :=
  ∀ left right, ValidWord left → ValidWord right →
    (∀ n, ChurchDomain left n ↔ ChurchDomain right n) → (p left ↔ p right)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical
