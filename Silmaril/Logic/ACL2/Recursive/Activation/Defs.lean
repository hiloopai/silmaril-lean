module

public import Silmaril.Logic.ACL2.Recursive.Defs
public import Mathlib.Logic.Relation

@[expose] public section

/-!
Activations of a recursive block.

`Body.evalWith`, and with it the admitted interpretation (`interpretBy`), evaluates the recursive
calls on the taken branches of a body, and `Body.CallsSatisfy` quantifies over the same calls.
`Body.Activates env body next` says that `next` is one of them: every call predicate the body
satisfies at `env` holds of `next`. `Body.callsSatisfy_iff` shows the converse, so a body satisfies a
call predicate exactly when every activation does. `Block.Reaches` is the reflexive-transitive
closure of a block's activations, the calls of a recursion started at a given call. No second
evaluator or trace structure is involved.
-/

namespace Silmaril.Logic.ACL2.Recursive

variable {S R : Signature} {n : Nat}

/-- `next` is a recursive call on the taken branches of `body` at `env`. -/
def Body.Activates (M : Model S) (env : Env M n) (body : Body S R n)
    (next : Call R M.primitives.Value) : Prop :=
  ∀ p, body.CallsSatisfy M env p → p next

variable (B : Block S) (M : Model S)

/-- `next` is a recursive call on the taken branches of `state`'s body. -/
def Block.Activates (state next : Call B.members M.primitives.Value) : Prop :=
  (B.body state.symbol).Activates M state.args next

/-- The activations reachable from a call, including the call itself. -/
def Block.Reaches : Call B.members M.primitives.Value → Call B.members M.primitives.Value → Prop :=
  Relation.ReflTransGen (B.Activates M)

end Silmaril.Logic.ACL2.Recursive
