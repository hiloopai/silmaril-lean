module

public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Tree.Dagger

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Dagger.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder Dom

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem dagF_cont (c : X → Tree R (Y ⊕ X)) : ωScottContinuous (dagF c) :=
  proof_dagF_cont c

/-- `c† = c ; [ret, c†]` -/
theorem dagger_fix (c : X → Tree R (Y ⊕ X)) (x : X) :
    dagger c x = bind (c x) (Sum.elim ret (dagger c)) :=
  proof_dagger_fix c x

/-- `c†` is below every `φ` with `c ; [ret, φ] ⊑ φ`. -/
theorem dagger_le (c : X → Tree R (Y ⊕ X)) {φ : X → Tree R Y} (h : ∀ x, dagF c φ x ≤ φ x) :
    ∀ x, dagger c x ≤ φ x :=
  proof_dagger_le c h

theorem dagger_of_silent_step {c : X → Tree R (Y ⊕ X)} {x x₁ : X}
    (h : c x = ret (Sum.inr x₁)) : dagger c x = dagger c x₁ :=
  proof_dagger_of_silent_step h

theorem dagger_of_silent {c : X → Tree R (Y ⊕ X)} {x x' : X} (h : Silent c x x') :
    dagger c x = dagger c x' :=
  proof_dagger_of_silent h

open Classical in
/-- If `c† x` is not `⊥`, finitely many silent rounds from `x` lead to a state at which the
body does not return to the loop at once. -/
theorem dagger_ne_bot {c : X → Tree R (Y ⊕ X)} {x : X} (h : dagger c x ≠ ⊥) :
    ∃ x', Silent c x x' ∧ (∀ x'', c x' ≠ ret (Sum.inr x'')) ∧ dagger c x = dagger c x' :=
  proof_dagger_ne_bot h

end Tree

end SSA
