module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqRefCut.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rule `det` with the refinement of the calculus as its premise
(notes/concurrent/theorems.md (L3) (d); notes/concurrent/equations.md 4.10, 4.11)

The calculus defines `r ≲ r' at P` as an equation ([equations 4.11]):

  `(let b = inhale (b : 1 + 1. emp); case b {ιl _. r; ιr _. r'}) = r' : P`

Here that equation, read as equality at a type (`TEqAt`), gives the refinement of first segments
along frames (`CRefReg`) that `teqAt_det_total` takes, where `r'` has `det`.  So the rule `det`
with its right side valid in the total mode holds with the premise `r ≲ r'` as the calculus
writes it.  No rule is added and no law.

* `CTm.choice r r'`: the region `let b = inhale (b : 1 + 1. emp); case b {ιl _. r; ιr _. r'}`.
* `CTm.den_choice`, `CTm.cut_den_choice`: its tree is the node `inhale` of the family that is
  `emp` at both values, before the tree of `r` at `ιl` and that of `r'` at `ιr`.
* `Model.step_choice`: the step of that node.  In every state it has the two outcomes, it keeps
  the state, and it makes no name.  It is never blocked and never waits: `emp` joins every state.
* `refNom_cut_choice`: so the first segment of each branch refines that of the choice along
  frames (`Machine.RefNom.of_step`).  The step is not seen along frames: a run beside an
  environment is observed at the states of the environment and at its exit, and the step is taken
  at the first state, which the part fits, and changes neither the part nor the state.
* `CRefReg.of_choice`: `r ≲ r'` in the form of the calculus, and `det` of `r'`, give `CRefReg`.
  `≈_T` of the choice with `r'` gives agreement of first segments with related ends
  (`Machine.TEqF.seg`); an end of `r'` is an exit or `stop`, since `r'` has `det`, and two such
  related ends are equal (`Machine.TEq.refNom_cut`).
* `teqAt_det`: the rule `det` with its right side total, with `r ≲ r'` as the calculus has it.
* `agreeAt_choice_self`, `teqAt_choice_self`: `r ≲ r`, for a valid `r` whose choice with itself is
  valid.  The premise of `teqAt_det` holds of something.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- The ghost choice of two regions: `let b = inhale (b : 1 + 1. emp); case b {ιl _. r; ιr _. r'}`
([equations 4.11]). -/
def CTm.choice (r r' : CTm T Γ l .reg) : CTm T Γ l .reg :=
  .inhale (.sum .unit .unit) Assn.emp (.case (.var .z) r.wk.wk r'.wk.wk)

/-- The family of the choice: `emp` at both values. -/
abbrev choiceFam (I : Model 𝔸 S W) (γ : I.env Γ) : Fam 𝔸 (I.ty (.sum .unit .unit)) W :=
  (Assn.emp : Assn I (.sum .unit .unit :: Γ)).fam γ

/-- The tree of the branch that a value of `1 + 1` chooses. -/
def pick {α : Type} (c c' : α) : I.ty (.sum .unit .unit) → α
  | .inl _ => c
  | .inr _ => c'

theorem pick_inl {α : Type} (c c' : α) (u : PUnit) : pick (I := I) c c' (.inl u) = c := rfl

theorem pick_inr {α : Type} (c c' : α) (u : PUnit) : pick (I := I) c c' (.inr u) = c' := rfl

end Ref

end SSA
