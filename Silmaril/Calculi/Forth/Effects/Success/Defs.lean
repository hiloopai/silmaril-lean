module

public import Silmaril.Calculi.Forth.Effects.Spec

/-!
# Structural derivations of successful Forth execution

A derivation exposes the two smaller runs of a call or branch. It counts
the same transitions as `Runs`, including the final halt of each block.
-/

@[expose] public section

namespace Silmaril.Calculi.Forth.Effects

variable {A N P W : Type} (rules : Rules A N P) (rel : PrimSpec A P W)

/-- A body's last step returns to its caller. As a standalone block this
same step would halt. The rule for a call counts it exactly once. -/
inductive Derives : Nat → Code A N P → Store A W → Store A W → Prop where
  | nil (s) : Derives 1 [] s s
  | lit {i a ws s t} (tail : Derives i ws ⟨a :: s.stack, s.world⟩ t) :
      Derives (i + 1) (.lit a :: ws) s t
  | prim {i p ws s u t} (reply : rel p s (.ok u)) (tail : Derives i ws u t) :
      Derives (i + 1) (.prim p :: ws) s t
  | call {i j x body ws s u t} (found : rules.dict x = some body)
      (callee : Derives i body s u) (tail : Derives j ws u t) :
      Derives (1 + i + j) (.call x :: ws) s t
  | branch {i j y z a stack ws s u t} (pop : s.stack = a :: stack)
      (callee : Derives i [.call (if rules.test a then y else z)] ⟨stack, s.world⟩ u)
      (tail : Derives j ws u t) :
      Derives (1 + i + j) (.branch y z :: ws) s t

end Silmaril.Calculi.Forth.Effects
