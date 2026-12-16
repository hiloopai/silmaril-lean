module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyPush.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqTrans.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyNode.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A step at a thread node, after an exchange

A thread of the pool with exchanges at a thread node exchanges its tree for the tree at the end
of a chain of `≈_T`, and steps.  The thread of the pool has a step too, from its own tree, and
the pool after it has an infinite run of the pool with exchanges (`unexchange`).

* `RelNom.ret_inv`, `TEq.thr_inv`: two trees at thread nodes that are in `≈_T` are at the same
  node, and their continuations are related at what the clause of the node gives.
* `Links`: the second pool is the first with other trees for some threads, each in `≈_T` with the
  tree before it, knowing some of the names `D`; `push_links`: an infinite run of the pool with
  exchanges is pushed along the links, by `push`.
* `Step.node_link`: a step at a thread node, with other continuations that are related to those
  of the node.  The step is the same one, with the same table and the same parts; the pools after
  the two steps are linked, at the thread and, for a `fork`, at the child.
* `TEq.known`: a link of a chain, which knows any names, is a link that knows the names of the
  state, by `TEq.forget`.
* `unexchange`: by induction on the chain, from its end.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-! ## Links between two pools -/

variable (M sem) in
/-- Links of `≈_T` between two pools: the second is the first with other trees for some threads,
each in `≈_T` with the tree before it, at the part of the thread, knowing some of the names
`D`. -/
inductive Links (D : Finset 𝔸) : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop
  | refl (σ : Cfg 𝔸 S W Fml X) : Links D σ σ
  | cons {σ τ : Cfg 𝔸 S W Fml X} {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} {I : Finset 𝔸} :
      σ.pool.val s = some (c, p) →
      M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem s) I c c' p → I ⊆ D →
      Links D (σ.setThr s c' p) τ → Links D σ τ

end Pool

end SSA
