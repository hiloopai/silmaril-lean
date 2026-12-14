module

public import Silmaril.Calculi.Forth.Typed.Open.Defs

/-! # A step bound for finite expansions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed

variable {A N P T W : Type} {S : Spec A P T} {d : Dictionary A N P}

/-- Maximum dispatch and return count before the suffix resumes.
A complete program also needs one step for the final halt. -/
def Finite.cost {ws : Code A N P} {i o : Shape T} : Finite S d ws i o → Nat
  | .skip => 0
  | .lit _ | .prim _ => 1
  | .seq f g => f.cost + g.cost
  | .call _ f => f.cost + 2
  | .branch _ y n => max y.cost n.cost + 2

namespace Open

open Effects

/-- The independent relational machine has no live path reaching the
budget. Terminal paths respect the postcondition. If primitives are
enabled, every live path (including the empty one) can take a step. -/
def Bounded (S : Spec A P T) (Q : Policy A W) (rules : Rules A N P) (rel : PrimSpec A P W)
    (o : Shape T) (budget : Nat) (c : Config A N P W) : Prop :=
  (∀ n d, Runs rules rel n c (.inr d) → n < budget ∧ (Enabled S Q rel → ¬ Stuck rules rel d)) ∧
  (∀ n r, Runs rules rel n c (.inl r) → n ≤ budget ∧ ReplyOK S Q o r)

end Open
end Silmaril.Calculi.Forth.Typed
