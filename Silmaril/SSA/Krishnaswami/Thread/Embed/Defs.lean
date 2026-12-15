module

public import Silmaril.SSA.Krishnaswami.Tree.MapSig.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The trees of the model as thread trees, and `spawn` (lab-assertions-threads.md 3.1 (f))

A tree of the model is a thread tree with no thread node.

* `Tree.thr`: a tree over `S`, read over `thrSig 𝔸 S`.  The action `⟨k, v⟩` is `⟨.inl k, v⟩`.
* `thr_ret`, `thr_bot`, `thr_node`, `thr_node_mk`, `thr_bind`, `thr_dagger`, `thr_injective`: it
  keeps the operations, and it is injective.
* `smul_thr`, `thr_supports`: it is equivariant, and a support of a tree supports its image.
* `Safe.safeT`: outside the total mode, a tree of the model that is safe with nothing shared
  (`Par/Safe.lean`) is safe as a thread tree, with any tokens, at any level and lockset.  The tokens
  and the lockset are the same at the end.
* `Tree.spawn c r`: fork the child `c`, detach it, go on with `r`.  `smul_spawn`, `supports_spawn`.
* `safeT_spawn`, `safeTot_spawn`: the rule of `spawn`.  The formula of the child has only the empty
  part.  No hypothesis of support is asked: the two premises give them.
* `supports_of_insert`: what `insert a D` supports for each `a ∉ D`, `D` supports.
  `Tree.supports_detach`: a support of `detach a; r`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X Y : Type u} [Nominal 𝔸 X]

/-! ## The embedding -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- A tree of the model as a thread tree: the action `⟨k, v⟩` is `⟨.inl k, v⟩`. -/
noncomputable def thr (c : Tree S.R X) : Tree (thrSig 𝔸 S).R X :=
  mapSig (fun a : S.Act => (⟨.inl a.kind, a.arg⟩ : (thrSig 𝔸 S).Act)) (fun _ => Equiv.refl _) c

/-! ## `spawn` -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- `spawn c; r`: fork the child `c`, detach it, go on with `r`. -/
noncomputable def spawn (c r : Tree (thrSig 𝔸 S).R X) : Tree (thrSig 𝔸 S).R X :=
  Tree.node ⟨.inr .fork, PUnit.unit⟩ fun b =>
    Sum.elim (fun a => Tree.node ⟨.inr .detach, a⟩ fun _ => r) (fun _ => c) b

end Tree

end SSA
