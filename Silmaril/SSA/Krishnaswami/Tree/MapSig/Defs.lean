module

public import Silmaril.SSA.Krishnaswami.Tree.Action.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/MapSig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A tree read over other actions

A map of actions `f : A → A'` with the same results, `g a : R' (f a) ≃ R a`, takes a tree over `R`
to a tree over `R'`: the node `a ▹ κ` is the node `f a ▹ (κ ∘ g a)`.

* `Raw.mapSig`, `Tree.mapSig f g`: the map, on labellings and on trees.  It asks nothing of `f`.
* `mapSig_ret`, `mapSig_bot`, `mapSig_node`, `mapSig_op`, `mapSig_bind`: it keeps the operations.
* `mapSig_cont`, `mapSig_mono`: it is ω-continuous.  `mapSig_dagger`: it keeps loops.
* `mapSig_injective`: it is injective if `f` is.  `mapSig_eq_bot_iff`, `mapSig_eq_ret_iff`.
* `node_congr`: two nodes with equal actions and equal subtrees are equal.
* `smul_mapSig`: over signatures with names, it is equivariant if `f` and `g` are.
  `mapSig_supports`: so a support of a tree supports its image.
-/

@[expose] public section

universe u

namespace SSA

open Nom OmegaCompletePartialOrder Dom

variable {A A' : Type u} {R : A → Type u} {R' : A' → Type u} {X Y : Type u}

namespace Raw

open Classical in
/-- The labelling of a tree over `R`, read over `R'`.  A path over `R'` is followed in the tree: a
step `(a', r')` at a node `a` with `a' = f a` is the step `(a, g a r')`. -/
noncomputable def mapSig (f : A → A') (g : ∀ a, R' (f a) ≃ R a) :
    Path R' → Raw R X → Part (X ⊕ A')
  | [], t => (t []).bind fun z => Part.some (Sum.map id f z)
  | s :: p, t => (t []).bind (Sum.elim (fun _ => Part.none) fun a =>
      if h : s.1 = f a then mapSig f g p (child t ⟨a, g a (h ▸ s.2)⟩) else Part.none)

end Raw

end SSA
