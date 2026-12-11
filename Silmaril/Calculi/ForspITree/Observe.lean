module

public import Silmaril.Calculi.ForspITree.Defs

/-! # Relational observations of a weak Forsp tree -/

@[expose] public section
namespace Silmaril.Calculi.ForspITree
open Forsp Elgot

variable {S D P W A : Type} (spec : PrimSpec S D P W)

/-- Take exactly one allowed reply. Choices are local to each event. -/
def Responds (t u : ITree.Tree (Event S D P W) A) : Prop :=
  ∃ p st k a, t = ITree.vis (.prim p st) k ∧ spec p st a ∧ k a = u

/-- The empty path includes all finite silent delays. -/
abbrev Reaches (t u : ITree.Tree (Event S D P W) A) : Prop :=
  Relation.ReflTransGen (Responds spec) t u

def Returns (t : ITree.Tree (Event S D P W) A) (a : A) : Prop :=
  Reaches spec t (ITree.ret a)

/-- An unanswered request, distinct from a returned fault and from bottom. -/
def Blocked (t : ITree.Tree (Event S D P W) A) : Prop :=
  ∃ p st k, t = ITree.vis (.prim p st) k ∧ ¬ ∃ a, spec p st a

def MayBlock (t : ITree.Tree (Event S D P W) A) : Prop :=
  ∃ u, Reaches spec t u ∧ Blocked spec u

/-- A single coherent path. It either answers events forever or reaches
silent divergence after finitely many replies and stays there. -/
def MayDiverge (t : ITree.Tree (Event S D P W) A) : Prop :=
  ∃ path : Nat → ITree.Tree (Event S D P W) A, path 0 = t ∧ ∀ n,
    Responds spec (path n) (path (n + 1)) ∨
      (path n = ITree.diverge ∧ path (n + 1) = ITree.diverge)

/-- The residual tree of an operational prefix. -/
noncomputable def residual [DecidableEq S] (rules : Rules S W) (r : ListResult S D P W) :
    Tree S D P W :=
  (classify r).elim ITree.ret (denote rules)

end Silmaril.Calculi.ForspITree
