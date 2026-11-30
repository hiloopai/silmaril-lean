module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
public import Init.Data.List.FinRange

/-!
# Counting binary lambda terms

The bit size is the length of the existing binary lambda encoding. The context
size is the number of available outer binders.
-/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting

/-- Enumerate the terms of bit length `n` in a context of `m` binders.
Abstractions come first, applications are ordered by the size of their left
subterm and then by the two subterms, and the variable (when available) comes last. -/
def terms (m : Nat) : (n : Nat) → List Term
  | 0 | 1 => []
  | n + 2 =>
    let abstractions := (terms (m + 1) n).map Term.lam
    let applications := (List.finRange (n + 1)).flatMap fun k =>
      (terms m k.val).flatMap fun fn =>
        (terms m (n - k.val)).map (Term.app fn)
    let variables := if n < m then [Term.var n] else []
    abstractions ++ applications ++ variables
termination_by n => n
decreasing_by
  all_goals first | omega | have := k.isLt; omega

/-- The number of terms of bit length `n` in a context of `m` binders. -/
def count (m n : Nat) : Nat := (terms m n).length

/-- The number of terms of bit length `n` with arbitrary free indices.
For this size, `n - 1` outer binders suffice to admit every term. -/
def countAll (n : Nat) : Nat := count (n - 1) n

/-- Retrieve the term with the given zero-based rank in `terms m n`. -/
def unrank (m n : Nat) (rank : Fin (count m n)) : Term :=
  (terms m n)[rank.val]'rank.isLt

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting
