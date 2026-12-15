module

public import Silmaril.SSA.Krishnaswami.Dom.ContMonad.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Trees (lab-assertions-theory.md 2.2–2.4, (M1))

A tree over a family of actions `R : Act → Type`, where `R a` is the type of results of the
action `a`, is a possibly infinite tree whose leaves are `ret x` or `⊥` and whose inner nodes
are an action with one child for each of its results.

As in 2.2 a tree is given by its labels: a partial function from paths, which are finite
sequences of results, to labels `ret x` or `node a`.  Here `⊥` is "no label": the function is
undefined at a leaf `⊥` and at every path that does not lead to a node of the tree.  With that
choice the order of 2.3 (`c ⊑ c'` when `c'` is `c` with some leaves `⊥` replaced by trees) is
the pointwise order of partial functions, and least upper bounds of chains are pointwise.

* `Raw R X`: partial functions from paths to labels.
* `Raw.Wf`: a path with a label is the extension, by a result of `a`, of a path labelled
  `node a`.
* `Tree R X`: the well-formed ones.
* `Tree.contMonad R`: trees are an ω-continuous monad, so by `SSA/Dom/ContMonad.lean` they give
  an indexed Elgot Freyd category, `Tree.indexedElgotFreyd R`.  This is (M1).
-/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder

variable {Act : Type u} (R : Act → Type u) {X Y Z : Type u}

/-- A path: a finite sequence of results of actions. -/
abbrev Path := List (Σ a, R a)

/-- A partial labelling of paths by `ret x` (`Sum.inl x`) or `node a` (`Sum.inr a`). -/
abbrev Raw (X : Type u) := Path R → Part (X ⊕ Act)

namespace Raw

variable {R}

/-- The subtree below the root at the result `s`. -/
def child (t : Raw R X) (s : Σ a, R a) : Raw R X := fun q => t (s :: q)

/-- The tree `ret x`. -/
def ret (x : X) : Raw R X
  | [] => Part.some (Sum.inl x)
  | _ :: _ => Part.none

/-- Sequencing: replace each leaf `ret x` of `t` by the tree `k x`. -/
def bind (k : X → Raw R Y) : Path R → Raw R X → Part (Y ⊕ Act)
  | [], t => (t []).bind (Sum.elim (fun x => k x []) fun a => Part.some (Sum.inr a))
  | s :: p, t => (t []).bind (Sum.elim (fun x => k x (s :: p)) fun _ => bind k p (child t s))

/-- Well-formed: a labelled path extends a path labelled by a node of the same action. -/
def Wf (t : Raw R X) : Prop := ∀ p s, (t (p ++ [s])).Dom → Sum.inr s.1 ∈ t p

theorem Wf.child {t : Raw R X} (h : Wf t) (s : Σ a, R a) : Wf (child t s) :=
  fun p s' hd => h (s :: p) s' hd

end Raw

end SSA
