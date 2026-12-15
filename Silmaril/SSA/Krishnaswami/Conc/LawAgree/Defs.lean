module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawBase.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongComm.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongHavoc.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongNew.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of the ghost operations, as two trees of the model before one continuation
(notes/concurrent/equations.md 4.8; theorems.md (L1))

Each law of the ghost operations is between two regions whose trees are two trees of the model
before one continuation, and the two trees of the model agree along frames at the state of each
part of the precondition (`Machine.AgreeNom`; the laws along frames of `Par/GhostAlong*.lean`).
That is said here once, with no relation between regions in it, and each relation between regions
has the laws from it: pools that show the same by the bridge (`AgreeAt.poolEqAt`;
`Conc/EqPoolLawGhost.lean`, `EqPoolLawComm.lean`, `EqPoolLawPeak.lean`), equality at a type by
`Machine.TEq.thrF_bind` (`Conc/EqTEqAt.lean`, `EqTEqLaw.lean`).

* `AgreeAt s s' P`: at each part of `P`, knowing the names of the environment and of the part, or
  more, the trees of `s` and `s'` are `a ; k` and `a' ; k` for two trees of the model `a` and `a'`
  that the names known support, and `a` and `a'` agree along frames at the state of the part, if
  both are safe as thread trees with the part.
* `AgreeAt.poolEqAt`: it is the hypothesis of `poolEqAt_of_agree`: from the bridge for pools, two
  such regions that are valid show the same as pools.
* The fifteen laws: `agreeAt_observe`, `agreeAt_exhaleWeaken`, `agreeAt_newDiscard`;
  `agreeAt_inhaleInhale`, `agreeAt_exhaleExhale`, `agreeAt_newCommOp`, `agreeAt_newCommInhale`,
  `agreeAt_newCommExhale`, `agreeAt_newCommObserve`, `agreeAt_newCommNew`; `agreeAt_havocAbsorb`,
  `agreeAt_havocIdem`, `agreeAt_inhaleExhale`, `agreeAt_newInhaleExhale`, `agreeAt_newInhale`.
* What the laws use.  `den_observe`, `den_exhale`, `den_inhale`, `den_new`, `den_op`, `den_havoc`:
  the tree of a region that starts with a ghost operation or an action; `state_mem_star`: the
  state of a part of `P ∗ F`, for `P` an assertion about the state, has a part in `P`;
  `supp_state_sub`.  `bind_two`, `bind_two'`, `supports_two`, `supports_two'`,
  `funSupports_ccont₂`: two steps and one continuation.  `Machine.SafeD.first_step`,
  `safeRet_exhale_inv`, `safeRet_observe_inv`, `safeRet_act_inv`, `safeRet_exhale_det`: what the
  safety of a first step gives.

No law takes that a side is valid.  What a law along frames asks of the part is read off the
safety of one of the two trees of the model, which `AgreeAt` gives to the agreement: a region that
starts with a step is safe only if the step does not fault from the part alone
(`Machine.SafeD.first_step`); an `exhale` of a determinate family does not fault only if the
state has a part in the family (`safeRet_exhale_inv`); and an `exhale` of a family that is not
determinate faults in the machine of threads (`safeRet_exhale_det`).  So the rules of
equations.md need no new premise for these laws.

Where what a law along frames asks comes from:

* `observe`, `exhale-weaken`: the precondition of the rule has `P[e/y]`.
* `exhale-exhale`: the part has both of what is exhaled.  The safety of the left tree.
* `new-commute`: the other operation does not fault from the part.  The safety of a tree.
* `havoc-absorb`, `havoc-idem`: the part has what is exhaled first, and both formulas are
  determinate.  The safety of the left tree.  These laws need (W2).
* `inhale-exhale`, `new-inhale-exhale`: the premises of the rules, availability and precision.
* `new-discard`, `inhale-inhale`, `new-inhale`: nothing is asked of the part.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- The trees of the two regions are two trees of the model before one continuation, at each part
of `P`, knowing the names of the environment and of the part, or more; the names known support the
two trees and the continuation; and the two trees agree along frames at the state of the part, if
both are safe as thread trees with the part. -/
def AgreeAt (s s' : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
      s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
      Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
      (Pool.SafeRet I.Mt T.sem D (Tree.thrF a) q.1 →
        Pool.SafeRet I.Mt T.sem D (Tree.thrF a') q.1 → I.Mt.AgreeNom D a a' q.1.1)

end Ref

end SSA
