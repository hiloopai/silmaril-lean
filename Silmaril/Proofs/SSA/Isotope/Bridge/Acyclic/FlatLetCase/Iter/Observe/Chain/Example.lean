module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example

/-! # Proofs: polling three times per iteration -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ChainExample

open RunExample (PollOp)
open QuotientExample (pollBody0 pollD0 oneReq pollK poll_step poll_visible)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice choiceModel mrun)
open PChain

local notation "LDer" => LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
local notation "Un" => (Ty.unit : Ty Unit)

theorem poll_phase : PhaseOneStep (false : Bool) pollD0 := ⟨oneReq, pollK, poll_step⟩

theorem three_steps : threeChain.Steps (false : Bool) := ⟨poll_phase, poll_phase, trivial⟩

theorem three_enum : threeChain.Enum := ⟨.unit, .unit, trivial⟩

def unitD : LDer BoundCtx.nil (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0) Un := .unit

/-- The split step's continuation, assembled from the per-phase pieces. -/
def K3 (s : CVal Unit PollOp (threeChain.state Un)) (e : LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit PollOp) :
    CVal Unit PollOp Un ⊕ CVal Unit PollOp (threeChain.state Un) :=
  Sum.elim (Sum.elim (fun x => Sum.map id Sum.inl (Sum.map id Sum.inr (pollK x e)))
    (fun x => Sum.map id Sum.inr (pollK x e))) (fun x => Sum.map id Sum.inl (Sum.map id Sum.inl (pollK x e))) s

/-- The split body's run, assembled from the per-phase pieces. -/
theorem split3_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp (threeChain.state Un)) :
    mrun (choiceModel false ch) (splitTopD threeChain pollD0) (env₀.snoc s) =
      oneStep (Sum.elim (Sum.elim oneReq oneReq) oneReq) K3 s :=
  mrun_disp _ _ _ (mrun_disp _ _ _ (mrun_wrapL _ _ (mrun_wrapR _ _ (poll_step ch)))
    (mrun_wrapR _ _ (poll_step ch))) (mrun_wrapL _ _ (mrun_wrapL _ _ (poll_step ch))) s

/-- Forgetting the phase commutes with one step (Elgot uniformity of `CObs`). -/
theorem iter_split3_poll :
    Silmaril.Elgot.iter (oneStep (Sum.elim (Sum.elim oneReq oneReq) oneReq) K3) (.inl (.inl ())) =
      Silmaril.Elgot.iter (oneStep (oneReq (T := Ty.unit)) pollK) () := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStep (Sum.elim (Sum.elim oneReq oneReq) oneReq) K3)
    (oneStep (oneReq (T := Ty.unit)) pollK) (fun _ => ()) (by
      funext x
      simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStep, bind_assoc, pure_bind]
      rcases x with (u | u) | u <;>
      · refine bind_congr fun y => ?_
        rcases y with v | v <;> rfl)
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

theorem entry3 (ch : Choice Unit PollOp) :
    mrun (choiceModel false ch) (entryD threeChain unitD) env₀ = pure (.inl (.inl ())) := by
  simp only [mrun, threeChain, unitD, entryD, injD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

/-- Whole-run equality of the split loop and the one-poll loop. -/
theorem split3_obsRuns :
    ObsRuns (false : Bool) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      (.iter (Morphism.CaseIter.embed (entryTop threeChain .unit)) (Morphism.CaseIter.embed (splitTop threeChain pollBody0)))
      (.iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed pollBody0)) Ty.unit := by
  refine (obsRuns_iff_irun (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation (entryD threeChain unitD))
      (Morphism.CaseIter.derivation (splitTopD threeChain pollD0)))
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation unitD)
      (Morphism.CaseIter.derivation pollD0))).mpr fun ch _ ρ _ => ?_
  have hρ : ρ = env₀ := funext fun i => i.elim0
  subst hρ
  rw [irun_iter_oneStep' _ _ (entry3 ch) (split3_step ch), irun_iter_oneStep' _ _ rfl (poll_step ch)]
  exact iter_split3_poll

/-- **Whole-run equality of the batched loops**: across phase splitting
(soundness of `Chain.regroup_abortEquiv`), then the computed run. -/
theorem three_one_obsRuns : ObsRuns (false : Bool) (BoundCtx.nil : BoundCtx (Ty Unit) 0) threePoll onePoll Ty.unit := by
  unfold threePoll onePoll
  rw [← embed_lbatch threeChain pollBody0, ← embed_lbatch PChain.nil pollBody0]
  have E : LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed (lbatch threeChain pollBody0)))
      (.iter (Morphism.CaseIter.embed (entryTop threeChain .unit))
        (Morphism.CaseIter.embed (splitTop threeChain pollBody0))) Ty.unit := by
    rw [embed_lbatch, embed_entryTop threeChain pollBody0, embed_splitTop]
    exact LetIter.LocallyNameless.Regroup.Chain.regroup_abortEquiv (toChain_wt threeChain pollD0)
      (Morphism.CaseIter.embed_hasType unitD.toHasType)
  have o := obsRuns_of_abortEquiv
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation unitD)
      (Morphism.CaseIter.derivation (batchD threeChain pollD0)))
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation (entryD threeChain unitD))
      (Morphism.CaseIter.derivation (splitTopD threeChain pollD0))) E
  exact fun ch htot ρ hρ => (o ch htot ρ hρ).trans (split3_obsRuns ch htot ρ hρ)

/-- **Three polls per iteration ≡ one poll per iteration**, by the
compositional reflection theorem. -/
theorem three_one_poll_abortEquiv_proof :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil threePoll onePoll
      Ty.unit :=
  (batched_abortEquiv_iff_obsRuns poll_visible .unit .unit threeChain .nil three_enum trivial pollD0 pollD0
    three_steps poll_phase trivial poll_phase unitD unitD (s₀ := ()) (s₀' := ()) (fun _ => rfl) (fun _ => rfl)).mpr
    three_one_obsRuns

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ChainExample
