module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Example

/-! # Regression: two genuinely recurring polling loops, equated from observations

`parityLoop` (state `unit + unit`, flipping a parity bit on every `inl`
reply) and `pollLoop` (state `unit`) poll the captured `x` until an `inr y`
reply, then exit with `y`.

- `pollLoop_pending`, `pollLoop_done`: for every `k`, the raw run under any
  choice primitive at `x = ()` has the history of `k` replies `inl ()`
  followed by a pending `poll ()`, and the history of `k` replies `inl ()`
  then `inr ()` completing with `()`. The loop recurs without bound. A
  LetCase term makes boundedly many requests, so no finite-unfolding
  certificate exists. That bound is not formalized here.
- `parity_poll_abortEquiv`: the loops are LetIter `AbortEquiv`, by
  `iter_abortEquiv_of_obsQuotient` with the common dispatcher `pollBody` and
  the state maps `s ↦ ()`. Its premises are discharged by computing the
  choice-model runs of single steps (`step_parity_run`, `step_poll_run`) and
  of the start states (`start_run`). No equation between the loops is assumed.
- `parityLoop_obs`: by soundness, the parity loop has the same raw
  observations, so it inherits the unbounded pending histories.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample

open RunExample (PollOp evInl evInr)
open LambdaSSA.Semantics (Env)
open LetCase.Structural.Finite.Stop.PureAtom (Choice CCall CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive obs encEnv)

theorem parity_poll_abortEquiv :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) xCtx parityLoop pollLoop
      Ty.unit :=
  parity_poll_abortEquiv_proof

theorem pollLoop_pending (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) (hx : env 0 = .unit) (k : Nat) :
    (Except.error (⟨.poll, ()⟩ : CCall Unit PollOp), (FreeMonoid.of evInl) ^ k) ∈
      obs Ty.unit (runTm (choicePrimitive false ch) env pollLoop) :=
  pollLoop_pending_proof ch env hx k

theorem pollLoop_done (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) (hx : env 0 = .unit) (k : Nat) :
    (Except.ok (() : CVal Unit PollOp Ty.unit), (FreeMonoid.of evInl) ^ k * FreeMonoid.of evInr) ∈
      obs Ty.unit (runTm (choicePrimitive false ch) env pollLoop) :=
  pollLoop_done_proof ch env hx k

theorem parityLoop_obs (ch : Choice Unit PollOp) (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) xCtx) :
    obs Ty.unit (runTm (choicePrimitive false ch) (encEnv ρ) parityLoop) =
      obs Ty.unit (runTm (choicePrimitive false ch) (encEnv ρ) pollLoop) :=
  parityLoop_obs_proof ch ρ

theorem parityLoop_pending (ch : Choice Unit PollOp) (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) xCtx)
    (k : Nat) :
    (Except.error (⟨.poll, ()⟩ : CCall Unit PollOp), (FreeMonoid.of evInl) ^ k) ∈
      obs Ty.unit (runTm (choicePrimitive false ch) (encEnv ρ) parityLoop) := by
  rw [parityLoop_obs]
  exact pollLoop_pending ch _ rfl k

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample
