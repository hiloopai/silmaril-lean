module

public import Silmaril.SSA.Krishnaswami.Seg.Base.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of iteration for the sets with marks (model 5.8; theorem (G2))

For `Obs.dagger` of `SSA/Seg/Base.lean`:

* `Obs.dagger_fix`: fixpoint, `f† = f ; [ret, f†]`.
* `Obs.dagger_nat`: naturality, `f† ; g = (f ; [g ; inl, inr])†`.  `Obs.dagger_map`: the case of a
  function of the results.
* `Obs.dagger_unif`: uniformity, for a function `t` of the loop states that keeps `lab`.
* `Obs.dagger_codiag`: codiagonal, `(f†)† = (f ; [id, inr])†`, for a body whose inner rounds
  without a move keep the dead ends of the loop state.  Its content is that an infinite chain of
  rounds of the merged loop has infinitely many outer rounds, or from some point only inner ones;
  this is asked twice, for the chains without a move (`silAt_codiag`) and for the chains with
  infinitely many marked moves (`infM_codiag`).
* `Obs.dagger_mono`: `dagger` is monotone for inclusion.
-/

@[expose] public section

universe e u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {X : Type u} {Y : Type v} {Z : Type w}

/-! ## Naturality -/

section Nat

variable {Y' : Type*} (f : Z → Obs E (Y ⊕ Z)) (g : Y → Obs E Y')

/-- The body of the loop on the right of naturality. -/
def natBody (z : Z) : Obs E (Y' ⊕ Z) :=
  bind (f z) (Sum.elim (fun y => bind (g y) fun y' => ret (Sum.inl y')) fun z' => ret (Sum.inr z'))

end Nat

end Obs

end SSA.Seg
