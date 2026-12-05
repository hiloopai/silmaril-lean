module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Defs
public import Silmaril.Semantics.NondeterministicTrace.Defs

/-! # Visible length bounds for finite observations

- `opCount t`: the number of primitive calls of a LetCase term on its
  longest branch. It counts every `op` node, adds the counts of sequenced
  subterms, and takes the larger count of the two `case` branches.
- `Bounded n p`: every outcome of a tagged finite observation `p` records
  at most `n` events, completed or pending.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Silmaril.Semantics.NondeterministicTrace

/-- Primitive calls on the longest branch of a LetCase term. -/
def opCount {ν Φ : Type} : {n : Nat} → LetCase.LocallyNameless.Tm ν Φ n → Nat
  | _, .fv _ => 0
  | _, .bv _ => 0
  | _, .op _ a => opCount a + 1
  | _, .let₁ a b => opCount a + opCount b
  | _, .unit => 0
  | _, .pair a b => opCount a + opCount b
  | _, .let₂ a b => opCount a + opCount b
  | _, .inl a => opCount a
  | _, .inr a => opCount a
  | _, .case e l r => opCount e + max (opCount l) (opCount r)
  | _, .abort a => opCount a

/-- Every outcome records at most `n` events. -/
def Bounded {E T A : Type} (n : Nat) (p : Tagged (FreeMonoid E) T A) : Prop :=
  ∀ o ∈ p.outcomes, o.2.toList.length ≤ n

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
