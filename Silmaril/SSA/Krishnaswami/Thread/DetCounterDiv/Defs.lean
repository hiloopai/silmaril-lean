module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/DetCounterDiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rule `det`: `Ψ_nb` of the right side is not enough
(notes/concurrent/equations.md 4.10, proofs-laws.md (L3) (d))

The statement about trees of the machine, with no thread node, that (L3) (d) was to be after
`DetCounter.det_false` (`Thread/PsiRoLaws.lean`):

  if `c` refines `c'` along frames (`RefNom s c c' h`), `c` has `Ψ_nb`, and `c'` has `Ψ_det` and
  `Ψ_nb`, then `c ≈_∥ c'` (`AgreeNom s c c' h`).

**It is false too**, in the machine of `DetCounter`, by divergence (`DetCounter.det_nb_false`).
At the part that holds the token, `c` is `⊥` and `c'` is `free; ⊥`.

* `c'` has `Ψ_det`: in the one frame it diverges and has no exit.
* `c'` has `Ψ_nb`: at each state that it comes to, it diverges.  So has `c`.
* `c` refines `c'` along frames: `c` has no exit, `c'` waits as `c` does, and diverges where `c`
  does.
* They do not agree: `c'` gives the token up and the environment takes it.  `c` holds the token,
  so the environment cannot move.  `c'` covers a state that `c` does not.

`Ψ_nb` says that at each state that a tree comes to it exits *or diverges*, and a tree that
diverges gives no part by which the frames that it passes are bounded.  The argument "the part of
the one outcome of the right side fits every frame that it passes, so the left side, which exits
in the first frame with that outcome, can wait through them" needs that the right side has an
exit at each state that it comes to: that it does not diverge beside any environment.  With that
hypothesis the statement is proved: `RefNom.agreeNom_of_det_total` (`Thread/DetTotal.lean`), where
the hypothesis is that the right side does not diverge from its part alone, which is what the
total mode gives.

The two trees have the action `free` only: there is no `take`, and nothing waits.

* `ARuns.bot_any`: a run of `⊥` is moves of the environment, and they are a run of any tree with
  the same part.
* `DetCounter.freeBot`, `DetCounter.psiDet_freeBot`, `DetCounter.psiNb_freeBot`,
  `DetCounter.refNom_bot_freeBot`, `DetCounter.not_agreeNom_bot_freeBot`.
* `DetCounter.det_nb_false`: the counterexample.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

namespace DetCounter

/-- `free; ⊥` -/
noncomputable def freeBot : Tree sig.{u}.R PUnit.{u + 1} := Tree.node aFree fun _ => ⊥

end DetCounter

end Machine

end SSA
