module

public import Silmaril.SSA.Krishnaswami.Seg.BaseLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseCodiag.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The codiagonal law for the sets with marks (model 5.8; theorem (G2))

`Obs.dagger_codiag`: `(f†)† = (f ; [id, inr])†`, for a body `f` whose inner rounds without a move
keep the dead ends of the loop state.

A chain of rounds of the merged loop is a chain of rounds of the outer loop and then rounds of the
inner loop (`reach_merge`).  An infinite chain of rounds of the merged loop has infinitely many
outer rounds, or from some point only inner ones.  This is asked for the chains without a move
(`silAt_merge`, with `silAt_outer` and `silAt_inner` for the converse) and for the chains with
infinitely many marked moves (`infM_merge`, with `infM_outer` and `infM_inner`).
-/

@[expose] public section

universe e u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {Y : Type v} {Z : Type w}

/-- The body of the merged loop: `f ; [id, inr]`. -/
def mergeBody (f : Z → Obs E ((Y ⊕ Z) ⊕ Z)) (z : Z) : Obs E (Y ⊕ Z) :=
  bind (f z) (Sum.elim ret fun z' => ret (Sum.inr z'))

end Obs

end SSA.Seg
