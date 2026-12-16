module

public import Silmaril.SSA.Refinement.NaturalOrder.Defs
public import Silmaril.SSA.Refinement.Outbox.N5

/-! Neel Krishnaswami, *ssa-v2*, concurrent invariant safety §1.3, N6.
Independent Silmaril trees using the same standard singleton as N5. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder

open Outbox.N5
variable {A X : Type} [DecidableEq A] [Infinite A]

/-- An ordinary standard read in a concurrent tree. -/
def read (l : A) (k : Val A → Program A X) : Program A X :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.read), l⟩ k

namespace N6

/-- Fork an immediately stopping child with the same pre- and postcondition. -/
def transfer (F : Std.Fml A) (r : Program A X) : Program A X :=
  Tree.node ⟨.inr .fork, (F, F)⟩
    (Sum.elim (fun a => Pool.joinN a r) (fun _ => Pool.stopN (fun _ => ⊥)))

def bad (l : A) : Code A :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.free), l⟩ fun _ => finish l

def test (l : A) : Code A :=
  read l fun x => if x = .num 0 then Tree.ret .unit else bad l

/-- The continuation for the zero case returns unit. The other branch
frees the cell and then tries to read it. -/
def program (l : A) : Code A := transfer (occupied l) (test l)

end N6
end SSA.Refinement.NaturalOrder
