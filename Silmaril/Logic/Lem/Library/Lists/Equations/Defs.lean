module

public import Silmaril.Logic.Lem.Library.Structural.Views

/-! # Operational equations for the accumulator-based Lem definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Equations
variable {α β : Type}

/-- Fix the function argument, but vary both accumulators. The cutoff
in list.lem is tested before incrementing the counter. -/
structure MapSteps (f : α → β) (tr : List β → List α → List β)
    (go : List α → Nat → List β) : Prop where
  trNil : ∀ a, tr a [] = a.reverse
  trCons : ∀ a x xs, tr a (x :: xs) = tr (f x :: a) xs
  nil : ∀ i, go [] i = []
  cons : ∀ x xs i, go (x :: xs) i = f x :: (if i < 5000 then go xs (i + 1) else tr [] xs)

/-- The active source definition of splitAt calls splitAtAcc [].
The non-accumulating recursion in the file is a comment. -/
structure SplitSteps (go : List α → Nat → List α → List α × List α) : Prop where
  nil : ∀ a n, go a n [] = (a.reverse, [])
  cons : ∀ a n x xs, go a n (x :: xs) =
    if n ≤ 0 then (a.reverse, x :: xs) else go (x :: a) (n - 1) xs

/-- Isabelle LemExtraDefs.find_indices increments the results of the
recursive call. Lem increments an argument of the call instead. -/
def indices (p : α → Bool) : List α → List Nat
  | [] => []
  | x :: xs =>
    let rest := (indices p xs).map Nat.succ
    if p x then 0 :: rest else rest

end Silmaril.Logic.Lem.Library.Lists.Equations
