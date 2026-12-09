module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example

/-! # Regression: a genuinely repeating effectful loop, and silent divergence

For every raw primitive and environment:
- `poll_region`, `poll_compiled`: the original `pollG` run and its compiled
  LetIter run are each the unique-up-to-weak-bisimilarity fixed point
  `T = poll x >>= (inl ↦ T, inr y ↦ exit y)`. Each `inl` reply takes the back
  edge again with the captured `x`.
- `spin_region`, `spin_compiled`: the effect-free self loop is `diverge`.

Typed finite histories (`RawChoice.obs`) under any choice-induced primitive
`choicePrimitive false ch`, where `poll` is effectful and therefore a visible
request:
- `poll_pending`: for every `k`, the history of `k` replies `inl ()`
  followed by a pending `poll ()` is observed;
- `poll_done`: for every `k`, `k` replies `inl ()` then `inr ()` complete with
  the packed exit `inl ()`;
- `spin_obs`: silent divergence has no finite observation.

Divergence convention of `obs`: it records completed returns and pending
prefixes. Infinite visible behavior shows up only through its finite pending
prefixes, and silent divergence contributes nothing. The tree equations above
are finer: they are weak bisimilarities.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region Event)
open Silmaril.Elgot.ITree (Tree diverge)
open LetCase.Structural.Finite.Stop.PureAtom (Choice CCall)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive obs)

section Any

variable {F : Type → Type} {α : Type} (instr : Primitive F PollOp α) (env : Env α)

theorem poll_region :
    region instr env pollG.erase =
      instr .poll (env 0) >>= pollNext (region instr env pollG.erase) (fun y => pure (0, y)) :=
  poll_region_proof instr env

theorem poll_compiled :
    runTm instr env (graphTm pollG rowU) =
      instr .poll (env 0) >>= pollNext (runTm instr env (graphTm pollG rowU)) (fun y => pure (.inl y)) :=
  poll_compiled_proof instr env

theorem spin_region : region instr env spinG.erase = diverge := spin_region_proof instr env

theorem spin_compiled : runTm instr env (graphTm spinG rowU) = diverge := spin_compiled_proof instr env

end Any

section Choice

local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp))
local notation "X" => (Ty.coprod Ty.unit Ty.empty : Ty Unit)

variable (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp))

theorem poll_pending (hx : env 0 = .unit) (k : Nat) :
    (Except.error (⟨.poll, ()⟩ : CCall Unit PollOp), (FreeMonoid.of evInl) ^ k) ∈
      obs X (runTm (choicePrimitive false ch) env (graphTm pollG rowU) : RT) :=
  poll_pending_proof ch env hx k

theorem poll_done (hx : env 0 = .unit) (k : Nat) :
    (Except.ok (Sum.inl () : Ty.denote (fun _ : Unit => LetCase.Structural.Finite.Stop.PureAtom.Code PollOp) X),
      (FreeMonoid.of evInl) ^ k * FreeMonoid.of evInr) ∈
      obs X (runTm (choicePrimitive false ch) env (graphTm pollG rowU) : RT) :=
  poll_done_proof ch env hx k

theorem spin_obs : obs X (runTm (choicePrimitive false ch) env (graphTm spinG rowU) : RT) = ∅ :=
  spin_obs_proof ch env

end Choice

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample
