module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Thms

/-! # Proofs: closed polling loops in the one-request fragment -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.QuotientExample

open RunExample (PollOp)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice choiceModel mrun pending)

theorem poll_visible : ∀ f : PollOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem eval_poll (ch : Choice Unit PollOp) (x : CVal Unit PollOp (instrSrc (τ := Ty Unit) PollOp.poll)) :
    (choiceModel false ch).eval PollOp.poll x = pending PollOp.poll x := by
  unfold choiceModel
  simp only [poll_visible PollOp.poll, ↓reduceIte]

theorem poll_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp Ty.unit) :
    mrun (choiceModel false ch) pollD0 (env₀.snoc s) = oneStep oneReq pollK s := by
  simp only [mrun, pollD0, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
  refine bind_congr fun y => ?_
  rcases y with u | v <;> rfl

theorem parity_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp Par) :
    mrun (choiceModel false ch) parityD0 (env₀.snoc s) = oneStep oneReq parityK s := by
  simp only [mrun, parityD0, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
  refine bind_congr fun y => ?_
  rcases y with u | v
  · split
    · split
      · rename_i c h₂
        have hs : s = .inl c := h₂
        subst hs
        simp only [pure_bind]
        rfl
      · rename_i c h₂
        have hs : s = .inr c := h₂
        subst hs
        simp only [pure_bind]
        rfl
    · rename_i b h₁
      exact absurd h₁ Sum.inl_ne_inr
  · rfl

/-- **Whole-run equality, in the fully visible model.** Forgetting the
parity commutes with one step (Elgot uniformity of `CObs`), so the two
loops have equal iterations at their starts. -/
theorem iter_parity_poll :
    Silmaril.Elgot.iter (oneStep (oneReq (T := Par)) parityK) (.inl ()) =
      Silmaril.Elgot.iter (oneStep (oneReq (T := Ty.unit)) pollK) () := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStep (oneReq (T := Par)) parityK)
    (oneStep (oneReq (T := Ty.unit)) pollK) (fun _ => ()) (by
      funext x
      simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStep, bind_assoc, pure_bind]
      refine bind_congr fun y => ?_
      rcases y with u | v <;> rfl)
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

theorem parity_poll_obsRuns_proof :
    ObsRuns (false : Bool) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      (.iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed pollBody0))
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed parityBody0)) Ty.unit := by
  refine (obsRuns_iff_irun (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation
      (.unit : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil .unit Ty.unit))
      (Morphism.CaseIter.derivation pollD0))
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation
      (.inl (B := Ty.unit) .unit : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
        BoundCtx.nil (.inl .unit) Par))
      (Morphism.CaseIter.derivation parityD0))).mpr fun ch _ ρ _ => ?_
  have hρ : ρ = env₀ := funext fun i => i.elim0
  subst hρ
  rw [irun_iter_oneStep' _ _ rfl (poll_step ch),
    irun_iter_oneStep' _ _ (by simp only [mrun, LetCase.LocallyNameless.Derivation.denote, pure_bind]; rfl)
      (parity_step ch)]
  exact iter_parity_poll.symm

theorem parity_poll_abortEquiv_proof :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed pollBody0))
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed parityBody0)) Ty.unit :=
  iter_abortEquiv_of_obsRuns_oneStep poll_visible .unit (.coprod .unit .unit)
    (.unit : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil .unit Ty.unit)
    (.inl (B := Ty.unit) .unit : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
      BoundCtx.nil (.inl .unit) Par)
    pollD0 parityD0 (fun _ => rfl)
    (fun _ => by simp only [mrun, LetCase.LocallyNameless.Derivation.denote, pure_bind]; rfl)
    poll_step parity_step parity_poll_obsRuns_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.QuotientExample
