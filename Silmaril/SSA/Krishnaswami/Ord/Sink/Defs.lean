module

public import Silmaril.SSA.Krishnaswami.Ord.Graph.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Sink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Ordinary SSA: sinking, and every derivation sinks to the dominator tree (ssa.md §3.5, §4.3)

A *sink* step on a dominance tree `D`, given by its parent function, moves some children `C` of a
node `a`, with their subtrees, under a sibling `b` of theirs.  It is the inverse of the "hoist" of
ssa.md §4.3.  The step is allowed when every jump to a block of `C` comes from the subtree of `b`
or of a block of `C` (the *jump condition*), which is what the jump premise of the rule dom asks
of the new tree.

Main results:

* `IsSink.isDer`, `Sink.isDer`: a sink step takes derivations to derivations.
* `IsSink.anc`, `IsSink.sanc`, `IsSink.anc_iff`: the ancestors after a sink step.
* `IsDer.exists_sink`: when every block is reachable, a derivation other than the dominator tree
  has a sink step.
* `IsDer.sink_domTree`: when every block is reachable, every derivation reaches the dominator tree
  by sink steps.

The two facts about paths that the proofs use are `IsDer.path_below`, that a subtree of a
derivation is entered only through its root, and its consequence `IsDer.dom_or_anc`.
-/

@[expose] public section

namespace SSA.Ord

variable {B X Y : Type}

namespace Flow

variable (F : Flow B X Y)

/-- `F.IsSink D D' a b C`: the tree `D'` is `D` with the children `C` of `a`, and their subtrees,
moved under their sibling `b`.  The field `jump` is the jump condition: an edge to a block of `C`
comes from the subtree of `b` or of a block of `C`. -/
structure IsSink (D D' : B → Option B) (a : Option B) (b : B) (C : Set B) : Prop where
  /-- some child is moved -/
  nonempty : C.Nonempty
  /-- `b` is a child of `a` -/
  par_b : D b = a
  /-- `b` is not moved -/
  not_mem : b ∉ C
  /-- the blocks of `C` are children of `a` -/
  par_mem : ∀ c ∈ C, D c = a
  /-- the blocks of `C` become children of `b` -/
  new_mem : ∀ c ∈ C, D' c = some b
  /-- the other blocks keep their parent -/
  new_not_mem : ∀ x, x ∉ C → D' x = D x
  /-- the jump condition -/
  jump : ∀ c ∈ C, ∀ j, F.edge j c → Anc D (some b) j ∨ ∃ c' ∈ C, Anc D (some c') j

/-- `F.Sink D D'`: a sink step from the tree `D` to the tree `D'`. -/
def Sink (D D' : B → Option B) : Prop := ∃ a b C, F.IsSink D D' a b C

end Flow

end SSA.Ord
