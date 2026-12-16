# Identity grades and Neel Krishnaswami’s C3

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) posed
the flowchart completeness question in *ssa-v2*,
`notes/lab-assertions.md` §6.4 and `notes/lab-assertions-ideas.md`
§6.7. The pin is `80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril proofs. They leave the calculus and the
[existing C3 proposition](../../../Silmaril/SSA/AssertionCompleteness/Targets/Defs.lean)
unchanged.

**Changing only the designated identity cannot change C3.** This
holds at every model, even for a fixed pair of terms and contract.
All-partial C3 still holds in two explicit algebras with defective
identities. The second violates all three hypotheses of the earlier
nested-control theorem simultaneously.

## Scope and assumptions

The positive instance uses
[`Partial.language`](../../../Silmaril/SSA/AssertionFlowcharts/Partial/Defs.lean).
All interpretations of a signature vary, even those where an action
can fault. Inputs and exits are unrestricted. Used actions take and
return unit. Pure expressions can use arbitrary data. Validity is
`SSA.Ref.EqReg` in **every** interpretation. It includes both safety
typings and agreement of machine outcomes in every frame. The
conclusion is a derivation in a chosen member with region axioms
disabled and the original `ControlEq` certificate. Entailments
and conditional value equalities are semantic premises there.
There is no extensionality rule.

Under these quantifiers every reachable unit action could fault.
[`Partial.C3_iff_pure`](../../../Silmaril/SSA/AssertionFlowcharts/Partial/Thms.lean)
reduces the problem to pure syntax, including nested fixes.
Changing the action class or allowing a readiness precondition
changes the result. See the [active-loop counterexamples](../../../Silmaril/SSA/AssertionFlowcharts/README.md).

The prose assumes laws on the identity for its predicates (F5,
§1.5). The port’s `lean/SSA/Ref/Judge.lean` gives `EffAlg` only
the implications needed by soundness. In
[`Nested.PureEffects`](../../../Silmaril/SSA/AssertionFlowcharts/Nested/Defs.lean)
the identity has all three predicates, is preserved by weakening,
and bounds its self-join. Here the **same three properties of any
family of grades**, one per context, suffice for all-partial C3.

## Public results

[Grades](../../../Silmaril/SSA/MorphismCompleteness/Grades.lean)
defines `rebase e g` by replacing only `one`.
[Rebase](../../../Silmaril/SSA/MorphismCompleteness/Rebase.lean)
transports proofs back to the original algebra.

| Declaration | Meaning |
| --- | --- |
| `bot_grade`, `abort_grade` | Either typing mode and every grade work on impossible inputs. |
| `restore_der`, `restore_control` | Transport arbitrary pinned derivations at the same modes, grades and contracts, preserving the control certificate when present. |
| `control_iff`, `C3_iff` | Bidirectional independence for control equations and C3 over any common language and class. |
| `partial_C3` | Apply nested completeness with any coherent family of pure grades. |
| `weakIdentity_C3` | The observation algebra with false identity still satisfies C3, though no predicate holds of that identity. |
| `sparse_C3`, `sparse_failures` | Even with all three identity conditions false, the separate true grade suffices. |
| `blind_no_pure` | In a one-grade algebra with no predicates, no rebasing satisfies the sufficient criterion. |

Only `bot` and `abort` in `lean/SSA/Ref/Sound.lean` directly return
the designated grade. For `bot`, type a silent back edge at the
desired grade and use `botEq` and `eqEffectReg` to transfer it.
For `abort`, the pure argument has empty type, so the precondition
entails false. All other rules transport unchanged. Typing premises
in C3 allow the full typing calculus. The proof transports the
equational certificates separately.

[BackEdge](../../../Silmaril/SSA/MorphismCompleteness/BackEdge.lean)
gives two further tests.

* `loop_control` compares two silent back edges carrying **arbitrary,
  possibly different payload types**, with arbitrary input assertion
  and exit record. It needs no effect laws. Both one-round labels
  are projections with the required promises. The second guard of
  `fixSim` thus permits a total mediator without a deterministic
  grade. Its block uses the grade of `inhale`. No inhale instruction
  occurs in either program or in the mediator.
* `transition_control` compares loops whose round is a pure
  expression deciding whether to exit or to update the argument.
  For this syntax, even with restrictive exits, it suffices to have
  some grade in each context whose self-join has all three predicates.
  The selected grades need satisfy no weakening or order law.

[SilentUpdates](../../../Silmaril/SSA/MorphismCompleteness/SilentUpdates.lean)
treats a loop that can change its payload on **every** round. Write
`update f v` for the back edge starting at `v` and carrying `f(x)`
next time. It has no exit.

* `update_den`, `update_valid` and `update_typed` prove divergence
  in every interpretation, the all-partial validity premise and
  independent typing at every grade.
* `update_control` uses a total mediator forgetting the payload.
  Only **one deterministic grade** in the context of the argument is
  needed. There is no bound on the data or number of rounds.
* `fixed_control` and `stable_control` need **no grade laws**.
  Unfold the fix with `update_step` a fixed number of times. Use
  the assertion that `f(x) = x` as the recursive entry condition.
  Conditional rewrite and label eta then give a projection. The
  bound must be uniform over admitted inputs. Stabilization refers
  to the data. The program runs forever.

[RigidLabels](../../../Silmaril/SSA/MorphismCompleteness/RigidLabels.lean)
tests two closed loops sharing **no exits**. Both diverge under every
interpretation. One uses a pure constant and repeatedly applies a
pure unary instruction. The other repeats at unit. In `Counter.model`
the instructions denote zero and successor. The scheduler and
singleton state are those of `SSA.Conservativity.Uniformity`. The
only base sort is discrete and the name injection of the standard
heap is replaced by a constant name map. This satisfies the
sequential soundness hypotheses and belongs to the class of all
interpretations. It is outside the standard heap class.

* `Counter.size_preserved` says every admitted return from a label
  promising **any** predicate in `blind` preserves the largest
  number in the input payload. A block cannot establish a promise
  from a region grade. Label composition, both fix typings and
  changes of effect by equations preserve the invariant.
* `Counter.finite_size` and `Counter.finite_fiber` imply that only
  finitely many admitted inputs to a promising label can return
  a given output. These statements include intermediate ghost code.
* `Counter.no_direct_simulation` excludes both guards of a direct
  simulation down to unit for **every** total mediator and any
  invariant admitting 1. A round takes 1 to 2, and any mediator
  returning unit takes 1 to size 0. Totality guarantees a return.

**Remaining question.** C3 for arbitrary nested pure control with
every bare `EffAlg` is unresolved here. In particular `blind` has
no deterministic grade. Failure of the rebasing criterion supplies
no counterexample to C3. The projection argument for `loop_control`
does not cover arbitrary payload updates in an infinite run.

## Reproduce

Build with `lake build --wfail +Silmaril.SSA.MorphismCompleteness.RigidLabels`.
Run the following with `lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean`.

```lean
module
import Silmaril.SSA.MorphismCompleteness.RigidLabels

open SSA SSA.Ref Silmaril.SSA.MorphismCompleteness.Grades
open Silmaril.SSA.AssertionCompleteness (Interpretation realize)

example {S : Sig} (i : Interpretation S) (sp : Specs i.model) :
    (Silmaril.SSA.AssertionFlowcharts.Partial.language S).C3 i sp (sparse i.model) :=
  sparse_C3 i sp

-- The first back edge carries a pair, the second a unit. No exit exists.
example {S : Sig} (i : Interpretation S) (sp : Specs i.model) :
    Silmaril.SSA.AssertionFlowcharts.PureLoop.Control sp (blind i.model)
      (LTyR.top (Γ := [])) (realize i.model (loop (.pair .unit .unit)))
      (realize i.model (loop .unit)) .top :=
  loop_control sp (blind i.model) .top (.pair .unit .unit) .unit .top

-- The first update changes left to right. All later updates keep right.
def flipOnce {S : Sig} :
    Tm S .pure [.sum .unit .unit] (.sum .unit .unit) := .inr .unit

example {S : Sig} (i : Interpretation S) (sp : Specs i.model) :
    Silmaril.SSA.AssertionFlowcharts.PureLoop.Control sp (blind i.model)
      .top (realize i.model (update flipOnce (.inl .unit)))
      (realize i.model (loop .unit)) .top := by
  apply stable_control _ _ _ _ _ _ 1
  intro γ w _
  change i.model.val flipOnce (γ, i.model.val (after flipOnce (.inl .unit) 1) γ) = _
  simp only [flipOnce, after, Tm.subst₁, Tm.subst]
  simp only [Model.val.eq_1, Model.var.eq_1, Model.val.eq_8, Model.val.eq_4]

open Silmaril.SSA.MorphismCompleteness

example (i : Interpretation Counter.sig) :
    (Silmaril.SSA.AssertionFlowcharts.Partial.language Counter.sig).Valid
      i () Counter.growing Counter.stationary () :=
  Counter.valid i

#print axioms Counter.finite_fiber
#print axioms Counter.no_direct_simulation
#print axioms update_control
#print axioms stable_control
#print axioms C3_iff
#print axioms sparse_C3
#print axioms loop_control
```
