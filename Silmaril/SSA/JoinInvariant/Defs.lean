module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-! Neel Krishnaswami's fork–join example (*ssa-v2*, concurrent/hiding.md §2, N5).
See `NOTICES/KrishnaswamiSSA`. The heap and read action are standard. The
formula language has one two-valued predicate per address. -/

@[expose] public section
namespace SSA.JoinInvariant

open SepAlg
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]
noncomputable section

/-- A heap cell and no tokens. Formula names are addresses. -/
def part (l : A) (n : ℕ) : Part A (Heap A) A := (Heap.single l (.num n), emp)

/-- Renaming the address renames the formula. At any address there is
only one choice of formula, with two possible contents. -/
def sem (l : A) : Set (Part A (Heap A) A) :=
  {p | ∃ n ≤ 1, p = part l n}

/-- Annotated trees for the ordinary heap actions and these formulas. -/
abbrev Code (A : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSigF A A (Std.modelD16 A).sig).R PUnit.{1}

/-- Read the owned cell and discard the reply. -/
def finish (l : A) : Code A :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.read), l⟩ fun _ => Tree.ret .unit

/-- Give the cell to an immediately stopping child, join and read. -/
def exampleTree (l : A) : Code A :=
  Tree.node ⟨.inr .fork, (l, l)⟩
    (Sum.elim (fun a => Pool.joinN a (finish l)) (fun _ => Pool.stopN (fun _ => ⊥)))

end
end SSA.JoinInvariant
