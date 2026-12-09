module

public import Silmaril.Logic.ACL2.Recursive.Activation.Defs
public import Silmaril.Logic.ACL2.Recursive.Thms
import Silmaril.Proofs.Logic.ACL2.Recursive.Activation

@[expose] public section

namespace Silmaril.Logic.ACL2.Recursive

variable {S R : Signature} {n : Nat}

/-- Every body satisfies its own activation predicate. -/
theorem Body.activates_self (M : Model S) (env : Env M n) (body : Body S R n) :
    body.CallsSatisfy M env (body.Activates M env) :=
  Proofs.Logic.ACL2.Recursive.Activation.activates_self M env body

/-- A body satisfies a call predicate exactly when every one of its activations does: the
activations are exactly the calls `CallsSatisfy` quantifies over. -/
theorem Body.callsSatisfy_iff (M : Model S) (env : Env M n) (body : Body S R n)
    (p : Call R M.primitives.Value → Prop) :
    body.CallsSatisfy M env p ↔ ∀ next, body.Activates M env next → p next :=
  ⟨fun h _ activates => activates p h, fun h => (body.activates_self M env).mono h⟩

variable {B : Block S} {M : Model S}

/-- The same for a block's call states. -/
theorem Block.callsSatisfy_iff (state : Call B.members M.primitives.Value)
    (p : Call B.members M.primitives.Value → Prop) :
    (B.body state.symbol).CallsSatisfy M state.args p ↔ ∀ next, B.Activates M state next → p next :=
  Body.callsSatisfy_iff M state.args (B.body state.symbol) p

/-- Guard closure. If every guarded call's body sends the guard to each of its activations, then
every activation reached from a guarded call is guarded. -/
theorem Block.reaches_guarded (guard : Call B.members M.primitives.Value → Prop)
    (step : ∀ state, guard state → (B.body state.symbol).CallsSatisfy M state.args guard)
    {start state : Call B.members M.primitives.Value} (initial : guard start)
    (reaches : B.Reaches M start state) : guard state := by
  induction reaches with
  | refl => exact initial
  | tail _ activates ih => exact activates guard (step _ ih)

/-- With a termination witness, each activation is smaller than its caller, so no chain of
activations is infinite. -/
theorem Block.activates_wellFounded {lt : Call B.members M.primitives.Value →
      Call B.members M.primitives.Value → Prop}
    (wf : WellFounded lt) (h : B.TerminatesBy M lt) :
    WellFounded (fun next state => B.Activates M state next) :=
  Subrelation.wf (fun {_ state} activates => activates _ (h state)) wf

end Silmaril.Logic.ACL2.Recursive
