module

public import Silmaril.SSA.SSAClosurePaths.Defs

/-! # Finite operational prefixes, including pending primitive invocations -/

@[expose] public section

namespace SSA.Closure.Paths

variable {M : Schema} {I : Runtime M} {A Z : Type}

namespace Machine

variable (g : Machine I A Z)

/-- Execute the plan instruction by instruction. A right result transfers
to the next block. An invocation can be observed before it has a reply. -/
inductive Visit (g : Machine I A Z) : Plan I (Z ⊕ A) → Word I → Head I Z → Prop
  | ret (v : Z) : Visit g (.done (.inl v)) [] (.ret v)
  | branch (b : A) : Visit g (.done (.inr b)) [] .jump
  | transfer {b w z} : Visit g (g b) w z → Visit g (.done (.inr b)) (none :: w) z
  | silent (p) : Visit g (.tick p) [] .jump
  | tick {p w z} : Visit g p w z → Visit g (.tick p) (none :: w) z
  | query (q) (k) : Visit g (.ask q k) [] (.ask q)
  | answer {q k w z} (y : Reply I q) :
      Visit g (k y) w z → Visit g (.ask q k) (some ⟨q, y⟩ :: w) z

def Reaches (a : A) (w : Word I) (h : Head I Z) := g.Visit (g a) w h

/-- Primitive divergence is supplied independently of successful responses.
Its predicate may depend on the full ordered history of completed effects. -/
def External (prim : List (Event I) → Query I → Prop) (a : A) :=
  ∃ w q, g.Reaches a w (.ask q) ∧ prim (w.filterMap id) q

def MayDiverge (prim : List (Event I) → Query I → Prop) (a : A) :=
  g.Forever a ∨ g.External prim a

end Machine

end SSA.Closure.Paths
