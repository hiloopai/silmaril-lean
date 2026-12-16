module

public import Silmaril.SSA.ImplementationMaps.Pullback.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Fs.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms

/-! # Least expansion of possibly infinite trees in Neel Krishnaswami's *ssa-v2* §7.2 -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

variable {S T : ActSig} {X Z : Type}

open Classical in
/-- Expand one node. Return a final exit on the left or the next subtree on the right.
The index map also permits iteration over finitely supported trees. -/
noncomputable def round (C : Code S T) (j : Tree S.R X → Z) (e : Tree S.R X) :
    Tree T.R (X ⊕ Z) :=
  if h : ∃ a κ, e = Tree.node a κ then
    Tree.bind (C h.choose) fun b => Tree.ret (.inr (j (e.sub h.choose b)))
  else if h : ∃ x, e = Tree.ret x then Tree.ret (.inl h.choose)
  else ⊥

/-- Least iteration puts bottom on branches that silently expand forever. -/
noncomputable def expand (C : Code S T) (e : Tree S.R X) : Tree T.R X :=
  Tree.dagger (round C id) e

end SSA.Ref.ImplementationMaps
