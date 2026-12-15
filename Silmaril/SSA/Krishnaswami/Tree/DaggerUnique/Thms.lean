module

public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Tree.DaggerUnique

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/DaggerUnique.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A fixed point of a loop that is `⊥` where the loop is

`c†` is the least `φ` with `φ = c ; [ret, φ]`.  Another solution can differ from it only at a state
from which the rounds of the loop do nothing for ever, where `c†` is `⊥`.

* `Tree.bind_eq_bot`: when `t ; k` is `⊥`.
* `Tree.eq_dagger_of_fix`: a solution that is `⊥` wherever `c†` is, is `c†`.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- `t ; k` is `⊥` only if `t` is, or `t` is an exit at which `k` is `⊥`. -/
theorem bind_eq_bot {t : Tree R X} {k : X → Tree R Y} (h : bind t k = ⊥) :
    t = ⊥ ∨ ∃ x, t = ret x ∧ k x = ⊥ :=
  proof_bind_eq_bot h

/-- A solution of the equation of a loop is constant along rounds that do nothing. -/
theorem eq_of_silent_of_fix {c : X → Tree R (Y ⊕ X)} {H : X → Tree R Y}
    (hfix : ∀ x, H x = bind (c x) (Sum.elim ret H)) {x x' : X} (h : Silent c x x') :
    H x = H x' :=
  proof_eq_of_silent_of_fix hfix h

/-- A solution of the equation of a loop that is `⊥` wherever the loop is, is the loop. -/
theorem eq_dagger_of_fix {c : X → Tree R (Y ⊕ X)} {H : X → Tree R Y}
    (hfix : ∀ x, H x = bind (c x) (Sum.elim ret H)) (hbot : ∀ x, dagger c x = ⊥ → H x = ⊥)
    (x : X) : H x = dagger c x :=
  proof_eq_dagger_of_fix hfix hbot x

end Tree

end SSA
