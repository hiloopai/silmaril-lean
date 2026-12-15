module

public import Silmaril.SSA.Krishnaswami.Seg.BaseCodiag.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseImg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Iteration and the image under functions of the loop states, the results and the dead ends

`Obs.dagger_img`: let `t` be a function of the loop states, `v` of the results and `u` of the dead
ends, such that the body `G` at `t z` is the image of the body `F` at `z`, and such that the dead
ends of `t z` are the images of those of `z`.  Then the loop of `G` at `t z` is the image of the
loop of `F` at `z`.  `F` is asked to keep the dead ends of a loop state in a round with no move.

For the segments with names this is used twice: with the action of a permutation, which gives that
iteration commutes with the permutations, and with a binder `νB`, which gives that the loop of a
class is the loop of a representative under its names.
-/

@[expose] public section

universe e e' u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {E' : Type e'} {X : Type*} {Y : Type*} {Y' : Type*} {Z : Type*} {Z' : Type*}

/-- The image under a function of the results and a function of the dead ends. -/
def img (v : X → Y) (u : E → E') (A : Obs E X) : Obs E' Y where
  ex := {e | ∃ x, (e.1, x) ∈ A.ex ∧ v x = e.2}
  dead := {d | ∃ d₀, d₀ ∈ A.dead ∧ u d₀ = d}
  inf := A.inf

end Obs

end SSA.Seg
