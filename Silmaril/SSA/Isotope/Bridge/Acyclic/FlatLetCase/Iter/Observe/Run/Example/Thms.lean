module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs

/-! # Regression: typed runs of the compiled repeating and divergent loops

With `irun_obs`, the raw observations of the compiled `pollG` and `spinG`
loops become outcomes of the typed runs `irun (choiceModel false ch)` of
their exact typings `pollW.graphD` and `spinW.graphD`, where `iter` is the
Elgot iteration of `CObs`:

- `poll_irun_pending`: every `k` replies `inl ()` followed by a pending
  `poll ()`: unboundedly many loop iterations, each visible;
- `poll_irun_done`: every `k` replies `inl ()` then `inr ()` complete;
- `spin_irun`: the silent self loop has no outcome at all.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample

open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal CCall CVal choiceModel)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (encEnv)

variable (ch : Choice Unit PollOp)

/-- `poll` is effectful at purity `false`, so every choice is total there. -/
theorem choiceTotal_false : ChoiceTotal false ch := fun f hf => by
  cases f
  exact absurd hf Bool.noConfusion

theorem poll_irun_pending (ρ : BoundEnv (CVal Unit PollOp) (BoundCtx.nil.snoc Ty.unit)) (k : Nat) :
    (Except.error (⟨.poll, ()⟩ : CCall Unit PollOp), (FreeMonoid.of evInl) ^ k) ∈
      (irun (choiceModel false ch) pollW.graphD ρ).outcomes := by
  rw [← irun_obs (choiceTotal_false ch)]
  exact poll_pending ch _ rfl k

theorem poll_irun_done (ρ : BoundEnv (CVal Unit PollOp) (BoundCtx.nil.snoc Ty.unit)) (k : Nat) :
    (Except.ok (Sum.inl () : Ty.denote (fun _ : Unit => LetCase.Structural.Finite.Stop.PureAtom.Code PollOp) (Ty.coprod Ty.unit Ty.empty)),
      (FreeMonoid.of evInl) ^ k * FreeMonoid.of evInr) ∈
      (irun (choiceModel false ch) pollW.graphD ρ).outcomes := by
  rw [← irun_obs (choiceTotal_false ch)]
  exact poll_done ch _ rfl k

theorem spin_irun (ρ : BoundEnv (CVal Unit PollOp) BoundCtx.nil) :
    (irun (choiceModel false ch) spinW.graphD ρ).outcomes = ∅ := by
  rw [← irun_obs (choiceTotal_false ch)]
  exact spin_obs ch _

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample
