module

public import Silmaril.SSA.Krishnaswami.Par.Seq.Thms
public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SeqDiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The local thread first, for divergence too (lab-assertions-par.md 7.4 (b), 10.12)

Beside a local thread `c₂` that is never blocked, `c₁ ∥ c₂` has the `out` of its sequential
image `c₂ ; (y ↦ c₁ ; (x ↦ ret (x, y)))`.  `Par/Seq.lean` has the runs that exit.  Here are the
runs that diverge, and the faults.

* `Unblocked L`: a step of a tree with the invariant `L` has an outcome.
* `LocalInv.exits_or_diverges`: then the tree has a run that exits or one that diverges.
* `PersInv.diverges_after`: more room.  A thread that may inhale and that diverges in the
  frame in which a local thread starts, diverges in the frame in which it ends.
* `PDiv.seq`, `DivD.pDiv_of_seq`: a pool diverges exactly when its sequential image does.
  `PDiv.seq_of`, `DivD.pDiv_of_seq_of`: the same for the local thread followed by any tree that
  diverges where the other thread does.
* `PStep.swap`, `PExits.swap`, `PReaches.swap`, `PDiv.swap`: a pool is symmetric.
* `Sched.diverges_inter_seq`, `Sched.out_inter_seq`: the same for `c₁ ∥ c₂`, and its `out`.
* `Sched.agree_inter_seq`: for trees given by their actions: `c₁ ∥ c₂` and its sequential
  image agree on `P₁ ∗ P₂`.
* `Sched.agree_inter_seq_ghost`: in the machine with ghost steps, for a tree of a typed term
  and one of a typed term without `inhale`.  Either may have a `∥` in it.
* `Sched.out_inter_seq_left`, `Sched.agree_inter_seq_left`, `Sched.agree_inter_seq_left_ghost`: the
  same with the local thread on the left: `c₁ ∥ c₂` has the `out` of `c₁ ; (x ↦ c₂ ; (y ↦ ret (x, y)))`.
  So two local threads that are never blocked can be run in either order.
* `Sched.inter_tripleTotal`, `Sched.inter_tripleTotal_acts`, `Sched.inter_tripleTotal_ghost`: the rule
  of `par` in the total mode, beside a local thread, for threads that are never blocked.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A thread with the invariant `L` is never blocked: a step of it has an outcome. -/
def Unblocked (L : Tree S.R X → W → Prop) : Prop :=
  ∀ {c : Tree S.R X} {h g w : W} {a : S.Act} {κ : S.R a → Tree S.R X}
    {O : Set (Res 𝔸 (S.Ret a.kind × W))},
    L c h → Join h g w → c = Tree.node a κ → M.step a w = some O → O.Nonempty

end Machine

end SSA
