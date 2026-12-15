module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/DetTotal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rule `det`, for a right side that does not diverge
(notes/concurrent/equations.md 4.10, proofs-laws.md (L3) (d))

For trees of the machine, with no thread node.  The statement of (L3) (d) is false with `Ψ_det`
of the right side only (`DetCounter.det_false`, `Thread/PsiRoLaws.lean`), and false with `Ψ_nb`
of the right side added (`DetCounter.det_nb_false`, `Thread/DetCounterDiv.lean`).  Here it is
proved with one more hypothesis: the right side does not diverge from its part alone.

  `RefNom.agreeNom_of_det_total`: if `c` refines `c'` along frames (`RefNom s c c' h`), `c` has
  `Ψ_nb`, `c'` has `Ψ_det` and `Ψ_nb`, and `c'` has no run from `h` alone that diverges
  (`¬ M.Diverges c' h`), then `c ≈_∥ c'` (`AgreeNom s c c' h`).  The actions of the machine keep
  the frame (`PersAct`).

The last hypothesis is what the total mode of the typing gives for the first segment of a region
(`Machine.SafeDTot.not_diverges_cut`, `CValidRegT.not_diverges_cut`), and it is the hypothesis of
`discard` (`psiRo_discard`).  It is about the part alone, with no frame.  With actions that keep
the frame it is the same as "`c'` does not diverge beside any environment"
(`ADivAt.diverges_alone`): a step in a frame is a step from the part alone.

None of the three hypotheses on `c'` can be left out: without `Ψ_nb` of `c'`, `ret ()` and
`free; take; ret ()` (`DetCounter.det_false`: that right side does not diverge from its part);
without the last one, `⊥` and `free; ⊥` (`DetCounter.det_nb_false`).  `Ψ_nb` of `c` cannot be left
out either: a tree that is blocked at its first node refines every tree that covers what it
covers.

The argument.  Beside an environment at a state `q` whose frame fits `h`:

* `c` exits in the frame of `q`, with no move of the environment: it is not blocked there, and if
  it diverged there, `c'` would (`exit_first`).  Let `(x, h₁)` be the exit.  It is an exit of `c'`,
  so it is the one outcome of `c'` (`psiDet_along_unique`).
* At every state `q₂` that a run of `c'` comes to, `c'` has an exit: it is not blocked, and it does
  not diverge.  The exit is the one outcome, so it can be taken to be `(x, h₁)`
  (`AExitsTo.exact`), and so `h₁` fits the frame of `q₂` (`fits_of_exit`).
* So `ret x` with the part `h₁` goes through every move of the environment in a run of `c'`
  (`ARuns.ret_along`, `AInfs.ret_along`), and `c`, which exits first and then waits, shows what
  `c'` shows.  `c'` shows no divergence.

* `ADiv.diverges_alone`, `ARuns.div_alone`, `ADivAt.diverges_alone`: a divergence beside an
  environment is a divergence from the part alone.
* `DetCounter.freeRet`: `free; ret ()` at the part that holds the token has the three hypotheses
  on the right side (`DetCounter.det_total_freeRet`), so the rule holds at it
  (`DetCounter.agreeNom_freeRet`).

The form for regions is `Ref.teqAt_det_total` (`Conc/EqTEqDet.lean`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## A tree that has the three hypotheses on the right side -/

namespace DetCounter

/-- `free; ret ()` -/
noncomputable def freeRet : Tree sig.{u}.R PUnit.{u + 1} :=
  Tree.node aFree fun _ => Tree.ret PUnit.unit

end DetCounter

end Machine

end SSA
