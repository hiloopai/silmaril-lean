module

public import Silmaril.Calculi.MLIRSSA.Ordered.Institution.Thms
public import Silmaril.SSA.CalculusInstitution.Ordinary

/-! # Separate normal and exceptional exits in Neel Krishnaswami's SSA -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Exits

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.CalculusInstitution

variable {V : Type} {D : Dialect.{0,0} V PUnit} {g : Scope V} {b : Row V}

abbrev exits (b : Row V) : List (SSA.Ty (AtomSort V)) :=
  [packet b, .prod (.base .fault) (.base .state)]

/-- Branch to label zero on success and label one on fault. -/
def tree (c : Block D g b) : SSA.Rgn (sig D) [frame g] (exits b) :=
  .case (lower c) (.br (.s .z) (.var .z)) (.br .z (.var .z))

/-- The checked ordinary program includes the upstream dominance derivation. -/
noncomputable def graph (c : Block D g b) : SSA.Ord.WfProg (sig D) [frame g] (exits b) :=
  (tree c).strict.erase

/-- Krishnaswami's record of exits has an empty summand at the left. -/
def tag {ε σ α : Type} : EStateM.Result ε σ α → (PEmpty ⊕ ε × σ) ⊕ (α × σ)
  | .error e s => .inl (.inr (e, s))
  | .ok x s => .inr (x, s)

open Ordered.Institution

def treeEquation (S : Institution.Signature V) (e : Equation (blocks V) S) : Equation regions (sig S.op) :=
  ⟨([frame e.judgment.1], exits e.judgment.2), tree e.lhs, tree e.rhs⟩

noncomputable def graphEquation (S : Institution.Signature V) (e : Equation (blocks V) S) :
    Equation ordinary (sig S.op) :=
  ⟨([frame e.judgment.1], exits e.judgment.2), graph e.lhs, graph e.rhs⟩

end Silmaril.MLIRSSA.Ordered.Exits
