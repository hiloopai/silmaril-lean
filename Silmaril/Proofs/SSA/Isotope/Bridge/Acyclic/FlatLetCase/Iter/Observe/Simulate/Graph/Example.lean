module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Graph.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Graph
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Example.Defs

/-! # Proofs: `pollG` and the parity graph -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample

open RunExample (PollOp pollG rowU)
open LetCase.Structural.Finite.Stop.PureAtom (Choice choiceModel mrun PureInhabited)

local notation "LDer" => LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
local notation "Un" => (Ty.unit : Ty Unit)

theorem pollG_body₀ : dispatchG (List.ofFn rowU) (graphCode pollG rowU) 0 = Morphism.CaseIter.embed pollGBody := rfl

theorem pollG_body : dispatchG (List.ofFn rowU) (graphCode pollG rowU) 1 =
    LetIter.LocallyNameless.Tm.underBinder (Morphism.CaseIter.embed pollGBody) :=
  (rfl : dispatchG (List.ofFn rowU) (graphCode pollG rowU) 1 =
    LetIter.LocallyNameless.Tm.underBinder (dispatchG (List.ofFn rowU) (graphCode pollG rowU) 0)).trans
    (congrArg LetIter.LocallyNameless.Tm.underBinder pollG_body₀)

set_option maxHeartbeats 2000000 in
theorem parityG_body₀ :
    dispatchG (List.ofFn parRow) (graphCode parityG parRow) 0 = Morphism.CaseIter.embed parityGBody := rfl

set_option maxHeartbeats 2000000 in
theorem parityG_body : dispatchG (List.ofFn parRow) (graphCode parityG parRow) 1 =
    LetIter.LocallyNameless.Tm.underBinder (Morphism.CaseIter.embed parityGBody) :=
  (rfl : dispatchG (List.ofFn parRow) (graphCode parityG parRow) 1 =
    LetIter.LocallyNameless.Tm.underBinder (dispatchG (List.ofFn parRow) (graphCode parityG parRow) 0)).trans
    (congrArg LetIter.LocallyNameless.Tm.underBinder parityG_body₀)

theorem stepR_pollGBody_id : stepR pollGBody (.bv 0) = pollGBody := rfl

set_option backward.isDefEq.respectTransparency false

def pollGBodyD : LDer (xCtx.snoc P0) pollGBody (.coprod P0 P0) :=
  .case (A := Un) (B := Ty.empty) .bv
    (.let₁ (A := .coprod Un Un) (.op (f := PollOp.poll) (.bv (ι := 2)))
      (.case (A := Un) (B := Un) .bv (.inr (.inl (B := Ty.empty) (.bv (ι := 4)))) (.inl (.inl (B := Ty.empty) .bv))))
    (.abort .bv)

def parityGBodyD : LDer (xCtx.snoc Pp) parityGBody (.coprod P0 Pp) :=
  .case (A := Par) (B := Ty.empty) .bv
    (.let₁ (A := .coprod Un Un) (.op (f := PollOp.poll) (.bv (ι := 2)))
      (.case (A := Un) (B := Un) .bv
        (.inr (.inl (B := Ty.empty) (.case (A := Un) (B := Un) (.bv (ι := 2)) (.inr .unit) (.inl .unit))))
        (.inl (.inl (B := Ty.empty) .bv))))
    (.abort .bv)

def parityQD : LDer (xCtx.snoc Pp) parityQ P0 :=
  .case (A := Par) (B := Ty.empty) .bv (.inl .unit) (.inr .bv)

/-- One `pollG` step, then the identity state map. -/
def stepPollGD : LDer (xCtx.snoc P0) (.case pollGBody (.inl (.bv 0)) (.inr (.bv 0))) (.coprod P0 P0) :=
  .case (A := P0) (B := P0) pollGBodyD (.inl .bv) (.inr .bv)

/-- One `parityG` step, then forgetting the parity. -/
def stepParityGD : LDer (xCtx.snoc Pp)
    (.case parityGBody (.inl (.bv 0)) (.inr (LetCase.LocallyNameless.Tm.underBinder parityQ))) (.coprod P0 P0) :=
  .case (A := P0) (B := Pp) parityGBodyD (.inl .bv) (.inr (.case (A := Par) (B := Ty.empty) .bv (.inl .unit) (.inr .bv)))

theorem stepR_pollGBody_parity : stepR pollGBody parityQ =
    .case parityQ (.let₁ (.op .poll (.bv 2)) (.case (.bv 0) (.inr (.inl (.bv 4))) (.inl (.inl (.bv 0)))))
      (.abort (.bv 0)) := rfl

/-- Forgetting the parity, then one `pollG` step. -/
def stepRParityD : LDer (xCtx.snoc Pp) (stepR pollGBody parityQ) (.coprod P0 P0) :=
  .case (A := Un) (B := Ty.empty) parityQD
    (.let₁ (A := .coprod Un Un) (.op (f := PollOp.poll) (.bv (ι := 2)))
      (.case (A := Un) (B := Un) .bv (.inr (.inl (B := Ty.empty) (.bv (ι := 4)))) (.inl (.inl (B := Ty.empty) .bv))))
    (.abort .bv)

def startPollGD : LDer xCtx (.let₁ (.inl (.bv 0)) (.bv 0)) P0 :=
  .let₁ (A := P0) (.inl (B := Ty.empty) .bv) .bv

def startParityGD : LDer xCtx (.let₁ (.inl (.inl .unit)) parityQ) P0 :=
  .let₁ (A := Pp) (.inl (B := Ty.empty) (.inl (B := Un) .unit)) parityQD

theorem bind_eq_self_of {m : Type → Type} [Monad m] [LawfulMonad m] {A : Type} {x : m A} {k : A → m A}
    (h : ∀ a, k a = pure a) : x >>= k = x := by
  rw [show k = pure from funext h, bind_pure]

theorem step_pollG_run (ch : Choice Unit PollOp) (ρ : Isotope.Semantics.BoundEnv _ (xCtx.snoc P0)) :
    mrun (choiceModel false ch) stepPollGD ρ = mrun (choiceModel false ch) pollGBodyD ρ := by
  simp only [mrun, stepPollGD, pollGBodyD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  apply bind_eq_self_of
  intro e
  split <;> (rename_i h; rw [← Equiv.symm_apply_apply (Semantics.CoproductModel.coprodEquiv P0 P0) e, h]; rfl)

theorem step_parityG_run (ch : Choice Unit PollOp) (ρ : Isotope.Semantics.BoundEnv _ (xCtx.snoc Pp)) :
    mrun (choiceModel false ch) stepParityGD ρ = mrun (choiceModel false ch) stepRParityD ρ := by
  simp only [mrun, stepParityGD, parityGBodyD, stepRParityD, parityQD, LetCase.LocallyNameless.Derivation.denote,
    bind_assoc, pure_bind]
  split
  · simp only [pure_bind, bind_assoc, Equiv.apply_symm_apply]
    refine bind_congr fun r => ?_
    split
    · rename_i u hL
      split
      · split
        · simp only [pure_bind, Equiv.apply_symm_apply]
          split
          · simp only [pure_bind]
            rfl
          · rename_i hq
            exact absurd hq Sum.inl_ne_inr
        · rename_i y hR
          exact absurd (hL.symm.trans hR) Sum.inl_ne_inr
      · split
        · simp only [pure_bind, Equiv.apply_symm_apply]
          split
          · simp only [pure_bind]
            rfl
          · rename_i hq
            exact absurd hq Sum.inl_ne_inr
        · rename_i y hR
          exact absurd (hL.symm.trans hR) Sum.inl_ne_inr
    · rename_i y hL
      split
      · rename_i u hR
        exact absurd (hL.symm.trans hR) Sum.inr_ne_inl
      · simp only [pure_bind, Equiv.apply_symm_apply]
        rfl
  · rename_i b _
    exact (show PEmpty from b).elim

theorem start_G_run (ch : Choice Unit PollOp) (ρ : Isotope.Semantics.BoundEnv _ xCtx) :
    mrun (choiceModel false ch) startPollGD ρ = mrun (choiceModel false ch) startParityGD ρ := by
  simp only [mrun, startPollGD, startParityGD, parityQD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

theorem poll_pureInhabited' : PureInhabited (α := Unit) (Φ := PollOp) false := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem pollG_parityG_regionValidity_proof :
    RepairedRegionValidity (false : Bool) (RunExample.pollW).typed.erase parityW.typed.erase :=
  Witness.regionValidity_of_obsQuotient_proof poll_pureInhabited' RunExample.pollW parityW
    (i := 0) (i' := 0) (a := .bv 0) (a' := .inl .unit) rfl (by decide) rfl (by decide)
    (s := .inl (.bv 0)) (s' := .inl (.inl .unit)) rfl rfl
    (b := pollGBody) (b' := parityGBody) (q := .bv 0) (q' := parityQ) (d := pollGBody) (X := P0)
    pollG_body parityG_body
    (.inl (B := Ty.empty) .bv) (.inl (B := Ty.empty) (.inl (B := Un) .unit))
    pollGBodyD.toHasType parityGBodyD.toHasType .bv parityQD.toHasType
    .bv (.case .bv (.inl .unit) (.inr .bv)) pollGBodyD.toHasType
    (obsRuns_of_mrun stepPollGD pollGBodyD fun ch _ ρ => step_pollG_run ch ρ)
    (obsRuns_of_mrun stepParityGD stepRParityD fun ch _ ρ => step_parityG_run ch ρ)
    (obsRuns_of_mrun startPollGD startParityGD fun ch _ ρ => start_G_run ch ρ)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample
