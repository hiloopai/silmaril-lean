module

public import Silmaril.SSA.Krishnaswami.Par.Along.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Fs.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerUnique.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Cut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The first segment of a thread tree (notes/concurrent/model.md 5.9)

The first segment of a thread tree `c` is `c` cut at its thread nodes: a tree of the model whose
exits are the exits of `c` and the thread nodes of `c`.

* `Tree.End`: an end of a first segment.  It is an exit of the tree, or the tree at a thread node,
  with its continuation.  The tree at a node is kept as a tree with a finite support, so that the
  ends are a nominal set.
* `Tree.cut c`: the first segment of `c`.
* `Tree.cut_ret`, `Tree.cut_bot`, `Tree.cut_node`, `Tree.cut_thr`: the first segment of each kind of
  tree.  `Tree.cut_thrF`: a tree of the model is its own first segment.
* `Tree.smul_cut`: the first segment is equivariant.
* `Tree.cut_bind`: the first segment of `c ; d`.  It is the first segment of `c`, then at an exit `x`
  the first segment of `d x`, and at a thread node the node with `; d` after it.
* `Tree.cut_dagger`: the first segment of a loop.  It is the loop of the first segments of the
  rounds, in which a thread node leaves the loop with the rest of the loop after it.

* `Tree.fs_bind_node`: a thread node with a continuation after it, as a tree with a finite
  support.  `Tree.fs_sub_of_fs`: the continuations of a thread node with a finite support have
  finite supports.  `Tree.funSupports_ret_inl`: the exit, as an end, is equivariant.
* `Machine.AExits.cut_end`: an end of a run of a first segment beside an environment is an exit or
  the tree at a thread node.

`cut_bind` and `cut_dagger` are for trees with a finite support: the tree at a thread node is kept as
one.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X Y : Type u} [Nominal 𝔸 X]
  [Nominal 𝔸 Y]

variable (𝔸 Fml S X) in
/-- An end of a first segment: an exit, or the tree at a thread node. -/
abbrev End : Type u := X ⊕ FsTree 𝔸 (thrSigF 𝔸 Fml S) X

/-- One round of the cut, at a node.  A node of the model is done, and the cut goes on in the
subtree.  A thread node is an end. -/
noncomputable def cutNode : (a : (thrSigF 𝔸 Fml S).Act) →
    ((thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X) →
    Tree S.R (End 𝔸 Fml S X ⊕ Tree (thrSigF 𝔸 Fml S).R X)
  | ⟨.inl k, v⟩, κ => node (⟨k, v⟩ : S.Act) fun r => ret (.inr (κ r))
  | ⟨.inr k, v⟩, κ => ret (.inl (.inr (Tree.fs 𝔸 (node ⟨.inr k, v⟩ κ))))

/-- One round of the cut. -/
noncomputable def cutStep (t : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree S.R (End 𝔸 Fml S X ⊕ Tree (thrSigF 𝔸 Fml S).R X) :=
  t.elim (fun x => ret (.inl (.inl x))) cutNode ⊥

/-- The first segment of a thread tree. -/
noncomputable def cut (t : Tree (thrSigF 𝔸 Fml S).R X) : Tree S.R (End 𝔸 Fml S X) :=
  dagger cutStep t

theorem cut_ret (x : X) :
    cut (ret x : Tree (thrSigF 𝔸 Fml S).R X) = ret (.inl x) := by
  rw [cut, dagger_fix, cutStep, elim_ret, ret_bind]
  rfl

theorem cut_bot : cut (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = ⊥ := by
  rw [cut, dagger_fix, cutStep, elim_bot, bot_bind]

theorem cutStep_node (a : (thrSigF 𝔸 Fml S).Act)
    (κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X) :
    cutStep (node a κ) = cutNode a κ :=
  elim_node a κ _ _ _

/-- What follows an end of the first segment of `c`, in `c ; d`. -/
noncomputable def cutThen (d : X → Tree (thrSigF 𝔸 Fml S).R Y) :
    End 𝔸 Fml S X → Tree S.R (End 𝔸 Fml S Y)
  | .inl x => cut (d x)
  | .inr e => ret (.inr (Tree.fs 𝔸 (bind e.1 d)))

/-- What an end of the first segment of a round is, in the loop `c†`: an exit of the loop, a new
round, or a thread node with the rest of the loop after it. -/
noncomputable def cutLoop (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) :
    End 𝔸 Fml S (Y ⊕ X) → Tree S.R (End 𝔸 Fml S Y ⊕ X)
  | .inl (.inl y) => ret (.inl (.inl y))
  | .inl (.inr x) => ret (.inr x)
  | .inr e => ret (.inl (.inr (Tree.fs 𝔸 (bind e.1 (Sum.elim ret (dagger c))))))

end Tree

end SSA
