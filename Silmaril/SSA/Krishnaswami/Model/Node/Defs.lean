module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Node.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs of a node

What the model files use of the runs of a tree that begins with an action, in any machine.

* `Tree.supports_node_sub`, `Tree.supports_node_const`: supports.  `Tree.FinSupp`: a tree with a
  finite support; the tactic `fin_supp` finds one for a tree with no branching.
* `Step.node_inv`: a step of a node.  `Step.node_empty`, `Step.node_fin`: a step with no
  private name.
* `faults_node`, `exits_node`, `diverges_node`: a run of a node that faults, exits, or diverges.
* `faults_node_none`, `Faults.step_empty`: runs that fault.
* `pExits_node`, `pExits_node_ret`, `pExits_ret_node`, `pExits_ret_ret`: a run of a pool that
  exits.  `PExits.left_empty`, `PExits.right_empty`: a step of a pool with no private name.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

/-- A tree with a finite support.  A step with no private name needs one. -/
def Tree.FinSupp (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]
    (c : Tree S.R X) : Prop :=
  ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c

end SSA
