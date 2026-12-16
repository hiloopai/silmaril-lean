module

public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Erases.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# A tree with the nodes of some actions erased

`Ob` is a set of actions: those to erase (the ghost steps).  `Erases Ob c c'` says that `c'` is `c`
without its nodes of actions in `Ob`: where `c` has such a node `a ▹ κ`, the tree `c'` is the
erasure of `κ b`, for every result `b`.  So `c'` does not depend on the result of an erased node.

The relation is the greatest one such that

* `⊥` is erased to `⊥`, and `ret x` to `ret x`;
* a node `a ▹ κ` with `a ∉ Ob` is erased to a node `a ▹ κ'`, with `κ b` erased to `κ' b` at each
  `b`;
* a node `a ▹ κ` with `a ∈ Ob` is erased to `c'` if every `κ b` is, and, if `c'` is not `⊥`, every
  path of erased nodes from the root of `c` is finite (`ObFin`).

The last clause is what makes the relation a function of trees up to the choice at an erased
node.  Without it a tree all of whose nodes are erased, as that of a loop whose body is one ghost
step, would be related to every tree.  With it such a tree is erased to `⊥` only: the loop
`fix k. observe; k` is erased to `fix k. k`.

* `IsOb Ob c`: the root of `c` is a node of an action in `Ob`.
* `ObFin Ob c`: every path of nodes of actions in `Ob` from the root of `c` is finite.
* `ErasesF`, `Erases`: one unfolding, and the greatest relation.  `Erases.unfold`, `Erases.fold`,
  `Erases.coind` (coinduction up to the relation).
* `Erases.bot`, `Erases.ret`, `Erases.node`, `Erases.ob`: the four shapes.
* `Erases.of_bot`, `Erases.of_ret`, `Erases.of_node`, `Erases.of_ob`: what a tree of each shape is
  erased to.  `Erases.eq_bot`, `Erases.eq_ret`, `Erases.eq_node`: what is erased to a tree of each
  shape, if its root is not an erased node.
* `Erases.fin`: a tree that is erased to a tree other than `⊥` has no infinite path of erased
  nodes from its root.
* `Erases.bind`, `Erases.dagger`: erasure keeps sequencing and loops.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

section Defs

variable (Ob : Act → Prop)

/-- The root of the tree is a node of an action in `Ob`. -/
def IsOb (c : Tree R X) : Prop := ∃ (a : Act) (κ : R a → Tree R X), Ob a ∧ c = node a κ

/-- Every path of nodes of actions in `Ob` from the root of the tree is finite. -/
inductive ObFin : Tree R X → Prop
  | stop {c : Tree R X} : ¬ IsOb Ob c → ObFin c
  | step {a : Act} {κ : R a → Tree R X} : Ob a → (∀ b, ObFin (κ b)) → ObFin (node a κ)

/-- One unfolding of erasure. -/
def ErasesF (Q : Tree R X → Tree R X → Prop) (c c' : Tree R X) : Prop :=
  (c = ⊥ ∧ c' = ⊥) ∨ (∃ x, c = ret x ∧ c' = ret x) ∨
    (∃ (a : Act) (κ κ' : R a → Tree R X), ¬ Ob a ∧ c = node a κ ∧ c' = node a κ' ∧
      ∀ b, Q (κ b) (κ' b)) ∨
    ∃ (a : Act) (κ : R a → Tree R X), Ob a ∧ c = node a κ ∧ (∀ b, Q (κ b) c') ∧
      (c' ≠ ⊥ → ∀ b, ObFin Ob (κ b))

/-- **`c'` is `c` with its nodes of actions in `Ob` erased.**  The greatest relation that an
unfolding keeps. -/
def Erases (c c' : Tree R X) : Prop :=
  ∃ Q : Tree R X → Tree R X → Prop, Q c c' ∧ ∀ c c', Q c c' → ErasesF Ob Q c c'

end Defs

variable {Ob : Act → Prop}

theorem not_isOb_bot : ¬ IsOb Ob (⊥ : Tree R X) := by
  rintro ⟨a, κ, -, e⟩
  exact bot_ne_node a κ e

theorem not_isOb_ret (x : X) : ¬ IsOb Ob (ret x : Tree R X) := by
  rintro ⟨a, κ, -, e⟩
  exact ret_ne_node x a κ e

theorem not_isOb_node {a : Act} (ha : ¬ Ob a) (κ : R a → Tree R X) : ¬ IsOb Ob (node a κ) := by
  rintro ⟨a', κ', ha', e⟩
  obtain rfl := node_act_inj e
  exact ha ha'

end Tree

end SSA
