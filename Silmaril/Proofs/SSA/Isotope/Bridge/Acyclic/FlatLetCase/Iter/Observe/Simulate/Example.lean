module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Example.Thms

/-! # Proofs: two polling loops with different state spaces -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample

open RunExample (PollOp)
open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal choiceModel mrun PureInhabited)

local notation "LDer" => LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))

theorem stepR_pollBody : stepR pollBody (.unit) = pollBody := rfl

theorem poll_pureInhabited : PureInhabited (α := Unit) (Φ := PollOp) false := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- One step of `pollBody`, then the trivial state map. -/
def stepPollD : LDer (xCtx.snoc .unit) (.case pollBody (.inl (.bv 0)) (.inr .unit)) (.coprod .unit .unit) :=
  .case (A := Ty.unit) (B := Ty.unit) (C := Ty.coprod Ty.unit Ty.unit) (pollBodyD Ty.unit) (.inl .bv) (.inr .unit)

/-- One step of `parityBody`, then forgetting the parity. -/
def stepParityD : LDer (xCtx.snoc Par) (.case parityBody (.inl (.bv 0)) (.inr .unit)) (.coprod .unit .unit) :=
  .case (A := Ty.unit) (B := Par) (C := Ty.coprod Ty.unit Ty.unit) parityBodyD (.inl .bv) (.inr .unit)

theorem step_poll_run (ch : Choice Unit PollOp) (ρ : Isotope.Semantics.BoundEnv _ (xCtx.snoc .unit)) :
    mrun (choiceModel false ch) stepPollD ρ = mrun (choiceModel false ch) (pollBodyD .unit) ρ := by
  simp only [mrun, stepPollD, pollBodyD, LetCase.LocallyNameless.Derivation.denote, bind_assoc, pure_bind]
  refine bind_congr fun r => ?_
  split <;> simp only [pure_bind] <;> rfl

theorem step_parity_run (ch : Choice Unit PollOp) (ρ : Isotope.Semantics.BoundEnv _ (xCtx.snoc Par)) :
    mrun (choiceModel false ch) stepParityD ρ = mrun (choiceModel false ch) (pollBodyD Par) ρ := by
  simp only [mrun, stepParityD, parityBodyD, pollBodyD, LetCase.LocallyNameless.Derivation.denote, bind_assoc,
    pure_bind]
  refine bind_congr fun r => ?_
  split
  · split <;> simp only [pure_bind] <;> rfl
  · simp only [pure_bind]
    rfl

/-- The parity start `inl ()`, mapped to the common state. -/
def startParityD : LDer xCtx (.let₁ (.inl .unit) .unit) Ty.unit :=
  .let₁ (A := Par) (.inl (B := Ty.unit) .unit) .unit

/-- The polling start `()`, mapped to the common state. -/
def startPollD : LDer xCtx (.let₁ .unit .unit) Ty.unit :=
  .let₁ (A := Ty.unit) .unit .unit

theorem start_run (ch : Choice Unit PollOp) (ρ : Isotope.Semantics.BoundEnv _ xCtx) :
    mrun (choiceModel false ch) startParityD ρ = mrun (choiceModel false ch) startPollD ρ := by
  simp only [mrun, startParityD, startPollD, LetCase.LocallyNameless.Derivation.denote, pure_bind]

theorem parity_poll_abortEquiv_proof :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) xCtx parityLoop pollLoop
      Ty.unit :=
  iter_abortEquiv_of_obsQuotient poll_pureInhabited (a := .inl .unit) (a' := .unit) (b := parityBody)
    (q := .unit) (b' := pollBody) (q' := .unit) (d := pollBody)
    (.inl (B := Ty.unit) .unit) .unit parityBodyD.toHasType (pollBodyD Ty.unit).toHasType .unit .unit .unit .unit
    (pollBodyD Ty.unit).toHasType
    (obsRuns_of_mrun stepParityD (pollBodyD Par) fun ch _ ρ => step_parity_run ch ρ)
    (obsRuns_of_mrun stepPollD (pollBodyD Ty.unit) fun ch _ ρ => step_poll_run ch ρ)
    (obsRuns_of_mrun startParityD startPollD fun ch _ ρ => start_run ch ρ)

section Raw

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Event request)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive obs TObs)
open Silmaril.Elgot.ITree (Tree iterate vis)

theorem choice_poll (ch : Choice Unit PollOp) (v : Silmaril.Isotope.Value (RAtom Unit PollOp)) :
    choicePrimitive false ch .poll v = request .poll v := by
  have hp : ¬ IsPure false PollOp.poll := by simp [IsPure, instrEff, HasEff.eff]
  simp only [choicePrimitive, hp, ↓reduceIte]

theorem iterate_unfold {A B : Type} (f : A → Tree (Event PollOp (RAtom Unit PollOp)) (B ⊕ A)) (a : A) :
    iterate f a = f a >>= Sum.elim pure (iterate f) :=
  congrFun (Silmaril.Elgot.ITree.iterate_fixpoint f) a

theorem pollLoop_unfold (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) (hx : env 0 = .unit) :
    runTm (choicePrimitive false ch) env pollLoop =
      vis (Event.call .poll .unit)
        (RunExample.pollNext (runTm (choicePrimitive false ch) env pollLoop) (fun y => pure y)) := by
  simp only [pollLoop, runTm, Morphism.CaseIter.embed, pure_bind]
  conv_lhs => rw [iterate_unfold]
  simp only [bind_assoc, choice_poll, request, Silmaril.Elgot.ITree.vis_bind, pure_bind, Fin.val_one, Fin.val_zero,
    Fin.isValue, LambdaSSA.Semantics.extend_succ, LambdaSSA.Semantics.extend_zero, hx]
  congr 1
  funext r
  rcases r <;> simp [RunExample.pollNext, loopResult]

/-- The argument `()` of `poll`. -/
abbrev cvUnit : LetCase.Structural.Finite.Stop.PureAtom.CVal Unit PollOp (instrSrc (τ := Ty Unit) PollOp.poll) := ()

/-- The reply `inl ()`. -/
abbrev cvInl : LetCase.Structural.Finite.Stop.PureAtom.CVal Unit PollOp (instrTrg (τ := Ty Unit) PollOp.poll) :=
  Sum.inl ()

/-- The reply `inr ()`. -/
abbrev cvInr : LetCase.Structural.Finite.Stop.PureAtom.CVal Unit PollOp (instrTrg (τ := Ty Unit) PollOp.poll) :=
  Sum.inr ()

theorem pollLoop_pending_proof (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) (hx : env 0 = .unit) :
    ∀ k : Nat, (Except.error (⟨.poll, ()⟩ : LetCase.Structural.Finite.Stop.PureAtom.CCall Unit PollOp),
      (FreeMonoid.of RunExample.evInl) ^ k) ∈ obs Ty.unit (runTm (choicePrimitive false ch) env pollLoop)
  | 0 => TObs.pend PollOp.poll cvUnit _ (pollLoop_unfold ch env hx)
  | k + 1 => by
      rw [pow_succ']
      exact TObs.step PollOp.poll cvUnit _ cvInl (pollLoop_unfold ch env hx) (pollLoop_pending_proof ch env hx k)

theorem pollLoop_done_proof (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) (hx : env 0 = .unit) :
    ∀ k : Nat, (Except.ok (() : LetCase.Structural.Finite.Stop.PureAtom.CVal Unit PollOp Ty.unit),
      (FreeMonoid.of RunExample.evInl) ^ k * FreeMonoid.of RunExample.evInr) ∈
        obs Ty.unit (runTm (choicePrimitive false ch) env pollLoop)
  | 0 => by
      rw [pow_zero, one_mul, ← mul_one (FreeMonoid.of RunExample.evInr)]
      exact TObs.step PollOp.poll cvUnit _ cvInr (pollLoop_unfold ch env hx) (TObs.ret _ rfl)
  | k + 1 => by
      rw [pow_succ', mul_assoc]
      exact TObs.step PollOp.poll cvUnit _ cvInl (pollLoop_unfold ch env hx) (pollLoop_done_proof ch env hx k)

theorem parityLoop_obs_proof (ch : Choice Unit PollOp)
    (ρ : Isotope.Semantics.BoundEnv (LetCase.Structural.Finite.Stop.PureAtom.CVal Unit PollOp) xCtx) :
    obs Ty.unit (runTm (choicePrimitive false ch) (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.encEnv ρ)
      parityLoop) =
      obs Ty.unit (runTm (choicePrimitive false ch) (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.encEnv ρ)
        pollLoop) := by
  obtain ⟨da⟩ := LetIter.LocallyNameless.Derivation.ofHasType (Φ := PollOp) (Γ := (Ctx.nil : Ctx Empty (Ty Unit)))
    (β := xCtx) (t := parityLoop) (A := Ty.unit)
    (.iter (Morphism.CaseIter.embed_hasType (.inl .unit)) (Morphism.CaseIter.embed_hasType parityBodyD.toHasType))
  obtain ⟨db⟩ := LetIter.LocallyNameless.Derivation.ofHasType (Φ := PollOp) (Γ := (Ctx.nil : Ctx Empty (Ty Unit)))
    (β := xCtx) (t := pollLoop) (A := Ty.unit)
    (.iter (Morphism.CaseIter.embed_hasType .unit) (Morphism.CaseIter.embed_hasType (pollBodyD Ty.unit).toHasType))
  exact obs_eq_of_abortEquiv (RunExample.choiceTotal_false ch) da db parity_poll_abortEquiv_proof ρ

end Raw

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample
