module

public import Silmaril.SSA.Krishnaswami9BA.Tree.Erases.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Tree.Erases

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Erases.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

variable {Ob : Act → Prop}

theorem ErasesF.mono {Q Q' : Tree R X → Tree R X → Prop} (hQ : ∀ c c', Q c c' → Q' c c')
    {c c' : Tree R X} (h : ErasesF Ob Q c c') : ErasesF Ob Q' c c' :=
  ErasesF.proof_mono hQ h

namespace Erases

theorem unfold {c c' : Tree R X} (h : Erases Ob c c') : ErasesF Ob (Erases Ob) c c' :=
  proof_unfold h

/-- Coinduction, up to the relation. -/
theorem coind (Q : Tree R X → Tree R X → Prop)
    (hstep : ∀ c c', Q c c' → ErasesF Ob (fun d d' => Q d d' ∨ Erases Ob d d') c c')
    {c c' : Tree R X} (h : Q c c') : Erases Ob c c' :=
  proof_coind Q hstep h

theorem fold {c c' : Tree R X} (h : ErasesF Ob (Erases Ob) c c') : Erases Ob c c' :=
  coind (fun d d' => ErasesF Ob (Erases Ob) d d') (fun _ _ hd => hd.mono fun _ _ h => Or.inr h) h

/-! ### The four shapes -/

theorem bot : Erases Ob (⊥ : Tree R X) ⊥ := fold (Or.inl ⟨rfl, rfl⟩)

theorem ret (x : X) : Erases Ob (Tree.ret x : Tree R X) (Tree.ret x) :=
  fold (Or.inr (Or.inl ⟨x, rfl, rfl⟩))

/-- A node that is kept, with its subtrees erased. -/
theorem node {a : Act} {κ κ' : R a → Tree R X} (ha : ¬ Ob a)
    (h : ∀ b, Erases Ob (κ b) (κ' b)) : Erases Ob (Tree.node a κ) (Tree.node a κ') :=
  fold (Or.inr (Or.inr (Or.inl ⟨a, κ, κ', ha, rfl, rfl, h⟩)))

/-- A tree that is erased to a tree other than `⊥` has no infinite path of erased nodes from its
root. -/
theorem fin {c c' : Tree R X} (h : Erases Ob c c') (hc : c' ≠ ⊥) : ObFin Ob c :=
  proof_fin h hc

/-- A node that is erased: every subtree is erased to the same tree. -/
theorem ob {a : Act} {κ : R a → Tree R X} {c' : Tree R X} (ha : Ob a)
    (h : ∀ b, Erases Ob (κ b) c') : Erases Ob (Tree.node a κ) c' :=
  fold (Or.inr (Or.inr (Or.inr ⟨a, κ, ha, rfl, h, fun hc b => (h b).fin hc⟩)))

/-! ### What a tree of each shape is erased to -/

theorem of_bot {c' : Tree R X} (h : Erases Ob (⊥ : Tree R X) c') : c' = ⊥ :=
  proof_of_bot h

theorem of_ret {x : X} {c' : Tree R X} (h : Erases Ob (Tree.ret x : Tree R X) c') :
    c' = Tree.ret x :=
  proof_of_ret h

theorem of_node {a : Act} {κ : R a → Tree R X} {c' : Tree R X} (ha : ¬ Ob a)
    (h : Erases Ob (Tree.node a κ) c') :
    ∃ κ' : R a → Tree R X, c' = Tree.node a κ' ∧ ∀ b, Erases Ob (κ b) (κ' b) :=
  proof_of_node ha h

theorem of_ob {a : Act} {κ : R a → Tree R X} {c' : Tree R X} (ha : Ob a)
    (h : Erases Ob (Tree.node a κ) c') (b : R a) : Erases Ob (κ b) c' :=
  proof_of_ob ha h b

/-! ### What is erased to a tree of each shape, if its root is not an erased node -/

theorem eq_bot {c : Tree R X} (h : Erases Ob c ⊥) (hc : ¬ IsOb Ob c) : c = ⊥ :=
  proof_eq_bot h hc

theorem eq_ret {c : Tree R X} {x : X} (h : Erases Ob c (Tree.ret x)) (hc : ¬ IsOb Ob c) :
    c = Tree.ret x :=
  proof_eq_ret h hc

theorem eq_node {c : Tree R X} {a : Act} {κ' : R a → Tree R X}
    (h : Erases Ob c (Tree.node a κ')) (hc : ¬ IsOb Ob c) :
    ¬ Ob a ∧ ∃ κ : R a → Tree R X, c = Tree.node a κ ∧ ∀ b, Erases Ob (κ b) (κ' b) :=
  proof_eq_node h hc

end Erases

/-! ### Sequencing -/

/-- The paths of erased nodes of `c ; f` are finite, if `c` is erased to a tree other than `⊥`
and those of `f x` are, where that tree is `ret x`. -/
theorem ObFin.bind_of_erases {c c' : Tree R X} (h : Erases Ob c c') (hc : c' ≠ ⊥)
    {f : X → Tree R Y} (hf : ∀ x, c' = ret x → ObFin Ob (f x)) : ObFin Ob (c.bind f) :=
  ObFin.proof_bind_of_erases h hc hf

/-- **Erasure keeps sequencing.** -/
theorem Erases.bind {c c' : Tree R X} (h : Erases Ob c c') {f f' : X → Tree R Y}
    (hf : ∀ x, Erases Ob (f x) (f' x)) : Erases Ob (c.bind f) (c'.bind f') :=
  Erases.proof_bind h hf

/-! ### Loops -/

section Dagger

variable {c c' : X → Tree R (Y ⊕ X)}

/-- A round of the loop that does nothing is a round of the erased loop that does nothing. -/
theorem Erases.silent (hc : ∀ x, Erases Ob (c x) (c' x)) {x x' : X} (h : Silent c x x') :
    Silent c' x x' :=
  Erases.proof_silent hc h

/-- If the erased loop is not `⊥`, the loop is not `⊥`. -/
theorem dagger_ne_bot_of_erases (hc : ∀ x, Erases Ob (c x) (c' x)) {x : X}
    (h : dagger c' x ≠ ⊥) : dagger c x ≠ ⊥ :=
  proof_dagger_ne_bot_of_erases hc h

/-- If the erased loop is not `⊥`, the paths of erased nodes of the loop are finite. -/
theorem ObFin.dagger_of_erases (hc : ∀ x, Erases Ob (c x) (c' x)) {x : X}
    (h : dagger c' x ≠ ⊥) : ObFin Ob (dagger c x) :=
  ObFin.proof_dagger_of_erases hc h

/-- **Erasure keeps loops.**  A loop whose rounds are erased nodes only is erased to `⊥`. -/
theorem Erases.dagger (hc : ∀ x, Erases Ob (c x) (c' x)) (x : X) :
    Erases Ob (dagger c x) (dagger c' x) :=
  Erases.proof_dagger hc x

end Dagger

end Tree

end SSA
