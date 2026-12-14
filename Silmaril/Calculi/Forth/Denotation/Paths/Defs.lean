module

public import Silmaril.Calculi.Forth.Denotation.Defs

/-! # Observing a weak Forth tree under a primitive relation -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Denotation
open Effects Elgot

variable {A N P W B : Type} (spec : PrimSpec A P W)

/-- Follow one allowed reply. Repeated requests can receive different replies. -/
def Responds (t u : ITree.Tree (Event A P W) B) : Prop :=
  ∃ p st k a, t = ITree.vis (.prim p st) k ∧ spec p st a ∧ k a = u

/-- Follow finitely many replies. The weak tree already hides finite silent steps. -/
abbrev Reaches (t u : ITree.Tree (Event A P W) B) : Prop :=
  Relation.ReflTransGen (Responds spec) t u

/-- The path ends at a returned value, which may itself record a fault. -/
def Returns (t : ITree.Tree (Event A P W) B) (v : B) : Prop :=
  Reaches spec t (ITree.ret v)

/-- A visible request for which the relation allows no reply. -/
def Blocked (t : ITree.Tree (Event A P W) B) : Prop :=
  ∃ p st k, t = ITree.vis (.prim p st) k ∧ ¬ ∃ a, spec p st a

/-- Some finite path ends at an unanswered request. -/
def MayBlock (t : ITree.Tree (Event A P W) B) : Prop :=
  ∃ u, Reaches spec t u ∧ Blocked spec u

/-- One path either keeps taking replies forever or reaches silent divergence
and stays there. -/
def MayDiverge (t : ITree.Tree (Event A P W) B) : Prop :=
  ∃ path : Nat → ITree.Tree (Event A P W) B, path 0 = t ∧ ∀ n,
    Responds spec (path n) (path (n + 1)) ∨
      (path n = ITree.diverge ∧ path (n + 1) = ITree.diverge)

/-- The tree left by a finite machine execution. -/
noncomputable def residual (rules : Rules A N P) (r : Result A N P W) :
    ITree.Tree (Event A P W) (Reply A W) :=
  r.elim ITree.ret (tree rules)

end Silmaril.Calculi.Forth.Denotation
