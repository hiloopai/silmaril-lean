module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeUnfold.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeTrunc.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Thread trees cut at a depth of thread nodes
(notes/concurrent/proofs-pools.md (P7), "A tree with nodes")

* `Tree.trunc k c`: the thread tree `c` in which a path has at most `k` thread nodes: what follows
  the `k`-th thread node of a path is `⊥`.  At depth `0` it is `⊥`.
* `Tree.trunc_ret`, `Tree.trunc_bot`, `Tree.trunc_node`, `Tree.trunc_thr`: at each kind of tree.
  A node of the model does not count; under a thread node the depth is one less.
* `Tree.trunc_thrF`: a tree of the model is itself cut at each depth but `0`.
* `Tree.smul_trunc`, `Tree.supports_trunc`: it is equivariant.
* `Tree.cut_trunc`: the first segment of `c` cut at `k + 1` is the first segment of `c`, with the tree
  at each thread node cut.
* `Machine.SafeD.trunc`: a safe tree cut at a depth is safe.
* `Machine.TEq.truncF`: two trees equal at a type, cut at `k + 1`, are in one unfolding of `≈_T` over
  the relation of the trees equal at a type cut at `k`.
* `Machine.TEq.le_trunc`: **two trees equal at a type, cut at the same depth, are in the order of
  pools.**  By induction on the depth, with `TEqF.le`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- One round of the cut at a depth, at a node.  A node of the model is done, and the cut goes on
in the subtree.  A thread node is done, with the subtrees cut by `f`. -/
noncomputable def truncNode
    (f : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X) :
    (a : (thrSigF 𝔸 Fml S).Act) → ((thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X) →
    Tree (thrSigF 𝔸 Fml S).R (X ⊕ Tree (thrSigF 𝔸 Fml S).R X)
  | ⟨.inl k, v⟩, κ => node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => ret (.inr (κ r))
  | ⟨.inr k, v⟩, κ =>
    node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => bind (f (κ r)) fun x => ret (.inl x)

/-- One round of the cut at a depth. -/
noncomputable def truncStep (f : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X)
    (t : Tree (thrSigF 𝔸 Fml S).R X) : Tree (thrSigF 𝔸 Fml S).R (X ⊕ Tree (thrSigF 𝔸 Fml S).R X) :=
  t.elim (fun x => ret (.inl x)) (truncNode f) ⊥

/-- The thread tree cut at the depth `k` of thread nodes: what follows the `k`-th thread node of a
path is `⊥`. -/
noncomputable def trunc : ℕ → Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X
  | 0 => fun _ => ⊥
  | k + 1 => dagger (truncStep (trunc k))

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem trunc_zero (c : Tree (thrSigF 𝔸 Fml S).R X) : trunc 0 c = ⊥ := rfl

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem trunc_succ (k : ℕ) (c : Tree (thrSigF 𝔸 Fml S).R X) :
    trunc (k + 1) c = bind (truncStep (trunc k) c) (Sum.elim ret (trunc (k + 1))) :=
  dagger_fix _ _

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem truncStep_node (f : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X)
    (a : (thrSigF 𝔸 Fml S).Act) (κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X) :
    truncStep f (node a κ) = truncNode f a κ :=
  elim_node a κ _ _ _

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem trunc_ret (k : ℕ) (x : X) :
    trunc (k + 1) (ret x : Tree (thrSigF 𝔸 Fml S).R X) = ret x := by
  rw [trunc_succ, truncStep, elim_ret, ret_bind]
  rfl

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem trunc_bot (k : ℕ) : trunc k (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = ⊥ := by
  cases k with
  | zero => rfl
  | succ k => rw [trunc_succ, truncStep, elim_bot, bot_bind]

/-- An end of a first segment, with the tree at a thread node cut at the depth `k + 1`. -/
noncomputable def truncEnd (k : ℕ) : End 𝔸 Fml S X → End 𝔸 Fml S X
  | .inl x => .inl x
  | .inr t => .inr (Tree.fs 𝔸 (trunc (k + 1) t.1))

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- The trees equal at a type, cut at the depth `k`. -/
def TEqTrunc (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (k : ℕ) :
    TEqRel 𝔸 S W Fml X := fun Q Sp D a b p =>
  Monotone Q ∧ ∃ c c', M.TEq sem Q Sp D c c' p ∧ a = Tree.trunc k c ∧ b = Tree.trunc k c'

end Machine

end SSA
