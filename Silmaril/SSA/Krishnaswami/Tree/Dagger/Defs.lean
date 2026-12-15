module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Dagger.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Iteration of trees (lab-assertions-theory.md 2.2, 2.3 (c))

`dagger c`, for `c : X → T (Y + X)`, is `c†`: the least fixed point of `φ ↦ c ; [ret, φ]`.

A round of the loop that performs no action leaves nothing in the tree: if `c x = ret (inr x')`
then `c† x = c† x'`.  `Silent c x x'` says that `x'` is reached from `x` by such rounds.
`dagger_ne_bot` is what leastness gives about them: if `c† x` is not `⊥`, then after finitely
many silent rounds the loop reaches a state `x'` at which `c x'` is not `ret (inr _)`.
-/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder Dom

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- One unfolding of the loop with body `c`. -/
def dagF (c : X → Tree R (Y ⊕ X)) (φ : X → Tree R Y) : X → Tree R Y :=
  fun x => bind (c x) (Sum.elim ret φ)

/-- `c†` -/
noncomputable def dagger (c : X → Tree R (Y ⊕ X)) : X → Tree R Y := lfp (dagF c)

theorem bind_mono_right (t : Tree R X) {k k' : X → Tree R Y} (h : ∀ x, k x ≤ k' x) :
    bind t k ≤ bind t k' :=
  (contMonad R).bind_mono_right t h

/-- `x'` is reached from `x` by rounds of the loop that perform no action. -/
inductive Silent (c : X → Tree R (Y ⊕ X)) : X → X → Prop
  | refl (x : X) : Silent c x x
  | step {x x₁ x' : X} : c x = ret (Sum.inr x₁) → Silent c x₁ x' → Silent c x x'

end Tree

end SSA
