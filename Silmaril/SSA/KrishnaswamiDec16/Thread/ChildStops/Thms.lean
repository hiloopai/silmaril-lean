module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms
public import Silmaril.SSA.ThreadLaws.ChildStops.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.ChildStops

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/ChildStops.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Trees in which no child of a `fork` returns (equations.md 4.12, `fork-join`)

`Tree.bind` goes into both branches of a `fork` node: the parent and the child.  The child of a `fork`
in the tree of a term is `c ; stop`, which has no leaf `ret`, so that sequencing after the tree does
not change the child.  A tree that is not of a term may have a `fork` whose child returns, and
`fork-join` is false of it: on the right of the law the child goes on with what follows the body.

* `Tree.NoRet c`: the tree `c` has no leaf `ret`.  `NoRet.bind_eq`: sequencing after it does nothing.
  `NoRet.coind`: the property is the greatest that a leaf has not and the subtrees of a node keep.
* `Tree.Stops B c`: no leaf `ret` of `c` is below an edge in `B`.  `Stops.coind`; `stops_ret`,
  `Stops.bind`, `stops_node`, `stops_dagger`: the formers of trees keep it.
* `Tree.IsChild e`: the edge `e` of a path goes from a `fork` to its child.
* `Tree.ChildStops c`: **no leaf `ret` of `c` is below the child of a `fork`.**
* `ChildStops.sub`, `ChildStops.child`: the subtrees of a node have the property, and the child of a
  `fork` has no leaf `ret`.
* `childStops_fork`, `childStops_node`, `childStops_thrF`: a `fork` whose child has no leaf `ret`, a
  node of another kind, and a tree of the model.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

section Gen

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem Raw.bind_eq_of_noRet (k k' : X → Raw R Y) :
    ∀ (p : Path R) (t : Raw R X), (∀ q x, Sum.inl x ∉ t q) → Raw.bind k p t = Raw.bind k' p t :=
  Raw.proof_bind_eq_of_noRet k k'

end Gen

end Tree

end SSA
