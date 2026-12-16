module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Out.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms
public import Silmaril.SSA.Krishnaswami9BA.Tree.Erases.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolErase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# A pool with its ghost steps erased has the same outcomes

`G` is a set of kinds of action of the machine: the ghost steps.  A step of a kind in `G` that
does not fault leaves the state as it was, makes no name, and has an outcome
(`Machine.Stutters`).  Two pools are related (`PErases`) if they have the same threads, modes and
locks, and the tree of each thread of the second is the tree of the first with the nodes of kinds
in `G` erased (`Tree.Erases`, `Tree/Erases.lean`).  Then, if no run of the first pool faults, the
scheduler has the same `out` on the two: no run of the second faults, the runs that exit have the
same outcomes, and one diverges exactly if the other does.

Nothing is asked of the second pool.  It need not be safe, and its trees need have no formulas.

## The simulation

A ghost step of the first pool is no step of the second: the relation is kept, by the clause of
an erased node.  Any other step is the same step of the second pool.  In the other direction the
first pool takes the ghost steps of its threads first (`PErases.settle`): the tree of a thread
whose erasure is not `⊥` has no infinite path of ghost nodes from its root (`Tree.Erases.fin`), so
these steps end, and none faults.  A thread whose erasure is `⊥` is left alone.  Then a step of
the second pool is the same step of the first (`PErases.step_right`).

## Divergence

* A divergence of the second pool is one of the first (`PErases.diverges_left`): where a thread
  of the first is at a ghost node, it takes that step and the second pool waits; where no thread
  is, the two take the same step, or have a thread at `⊥`.  This does not ask that the second pool
  goes on: a thread of the second at `⊥` whose tree in the first is an infinite path of ghost
  nodes, as for `fix k. observe; k` and `fix k. k`, diverges in the first by its ghost steps.
* A divergence of the first pool is one of the second (`PErases.diverges_right`): if the second
  has a thread at `⊥` it diverges.  If not, no tree of the first has an infinite path of ghost
  nodes from its root, so the ghost steps of the pool from its state are well-founded
  (`acc_obStep`: a finite product of well-founded relations, `acc_update`), and a run that
  diverges comes to a step that is not a ghost step, which the second pool takes.

## Names

A ghost step makes no name.  The names of another step are new for the pool that takes it, and
need not be new for the other pool: the two trees of a thread do not have the same support.  The
runs are taken with names that avoid the other pool, by `PoolExits.chain`, `PoolFaultsIn.avoid` and
`diverges_run_step`.

* `acc_update`: a finite product of well-founded relations.
* `obAct 𝔸 S G`: the actions of thread trees of a kind in `G`.
* `Machine.Stutters M G`: the steps of the kinds in `G` are ghost steps.
* `PErases G σ τ`, `Settled G σ τ`, `ObStep G σ σ'`, `Machine.Quiet M σ w σ'`.
* `PErases.step_left`, `PErases.step_right`, `PErases.fault_left`, `PErases.done_right`,
  `PErases.done_left`, `PErases.settle`.
* `PErases.exits_right`, `PErases.exits_left`, `PErases.faults_left`, `PErases.diverges_right`,
  `PErases.diverges_left`.
* `PErases.out_eq`, and `Machine.out_eq_of_erases`: **the theorem**, for two pools and for two
  trees.

The file is at universe `0` because `PoolFault.smul` and `PoolFaultsIn` are (`RA/Out.lean`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type} [Nominal 𝔸 X]

/-! ## The erased actions of a thread tree -/

variable (𝔸 S) in
/-- The actions of thread trees that are actions of the machine of a kind in `G`. -/
def obAct (G : S.Kind → Prop) (a : (thrSig 𝔸 S).Act) : Prop :=
  match a.kind with
  | .inl k => G k
  | .inr _ => False

variable {G : S.Kind → Prop}

/-! ## Two pools, the second with the ghost steps erased -/

/-- **The pool `τ` is the pool `σ` with the nodes of kinds in `G` erased**: the same threads,
modes and locks, and the tree of each thread of `τ` is the erasure of its tree in `σ`. -/
structure PErases (G : S.Kind → Prop) (σ τ : St 𝔸 S X) : Prop where
  threads : σ.threads = τ.threads
  tree : ∀ i t t', σ.tree i = some t → τ.tree i = some t' → Tree.Erases (obAct 𝔸 S G) t t'
  mode : ∀ a, σ.mode a = τ.mode a
  lk : σ.lk = τ.lk

/-- No thread of `σ` whose erasure is not `⊥` is at a ghost node. -/
def Settled (G : S.Kind → Prop) (σ τ : St 𝔸 S X) : Prop :=
  ∀ i t t', σ.tree i = some t → τ.tree i = some t' → t' ≠ ⊥ → ¬ Tree.IsOb (obAct 𝔸 S G) t

/-- A ghost step of a thread of `σ`, to `σ'`. -/
def ObStep (G : S.Kind → Prop) (σ σ' : St 𝔸 S X) : Prop :=
  ∃ (i : Thr 𝔸) (k : S.Kind) (v : S.Arg k)
    (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X) (b : S.Ret k),
    G k ∧ σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) ∧ σ' = σ.setTree i (κ b)

/-! ## The ghost steps of a machine -/

namespace Machine

variable {M : Machine 𝔸 S W}

/-- **The steps of the kinds in `G` are ghost steps**: a step leaves the state as it was and makes
no name, and a step that does not fault has an outcome. -/
structure Stutters (M : Machine 𝔸 S W) (G : S.Kind → Prop) : Prop where
  same : ∀ (k : S.Kind) (v : S.Arg k) (w : W) (B : Finset 𝔸) (b : S.Ret k) (w' : W), G k →
    M.ActStep ⟨k, v⟩ w B b w' → w' = w ∧ B = ∅
  some : ∀ (k : S.Kind) (v : S.Arg k) (w : W), G k → M.step ⟨k, v⟩ w ≠ none →
    ∃ b : S.Ret k, M.ActStep ⟨k, v⟩ w ∅ b w

/-- A run of steps of the pool that make no name and leave the state of the machine. -/
inductive Quiet (M : Machine 𝔸 S W) : St 𝔸 S X → W → St 𝔸 S X → Prop
  | refl (σ : St 𝔸 S X) (w : W) : Quiet M σ w σ
  | step {σ σ₁ σ' : St 𝔸 S X} {w : W} :
      PoolStep M σ w ∅ σ₁ w → Quiet M σ₁ w σ' → Quiet M σ w σ'

end Machine

end SSA
