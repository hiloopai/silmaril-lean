# Native RA typing with inductive determinacy

**Every standard SSA derivation has the author's native RA judgment with
inductive SC run effects.** A stronger statement about individual rules
needs care. With arbitrary true native premises, invariant strengthening
can fail in either mode. A first-segment restoration test repairs it.

[**Neel Krishnaswami**][credit], *ssa-v2* at
`4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`,
`lean/SSA/RA/SafetyInstOrder.lean`,
`lean/SSA/SC/Conc/SoundRunsOrder.lean` and
`notes/concurrent/invariant-safety.md` §7.3 (G1).
The [inductive calculus](../krishnaswami-det-runs.md) and the
[original RA interpretation](ra-standard-order.md) remain separate.
The rule analysis and standard specialization here are independent
Silmaril proofs.

## Derivations and semantic premises

[Import][api] `Silmaril.SSA.RAInductiveOrder.Thms`. In
`SSA.RAInductiveOrder`, [`Native R j`][defs] abbreviates
`SSA.V4b3f8f5b.Ref.CJudg.SemInOrder` with native safety and the
standard SC pool equality at both flags. Take any non-atomic
`RAV.Over` on the standard heap, including `RAV.overT`.

| API | Claim |
| --- | --- |
| `standard` | Any standard `CDerOn` derivation gives `Native R j` and `j.RSafe R`. No rules need to be disabled. Equations carry separate endpoint safety. |
| `native_iff_single` | The inductive and single-witness interpretations agree even on arbitrary judgments at this heap. |
| `typing_step` | A typing step on true native premises is sound if invariant steps restore the input in the sense below. Equation axioms may be arbitrary. |
| `not_roInvAtR`, `bad_step` | On natural-number names, the universal native invariant premise fails for each mode. G1 gives a true premise and a false conclusion of the actual unguarded step. |
| `typing_steps_iff` | On these names, with permissions by flag and rule only, all allowed typing steps preserve native truth exactly when `roInv` is disabled at `false`. Typings never have flag `true`. |

For derivations the one-way inclusion of effects already suffices.
The converse for arbitrary standard premises uses the
[proved sequencing and loop laws][compat]. The safety relation,
derivations and pool equations are shared. No equivalence of the
effect interpretations for arbitrary machines is assumed.

## How to check invariant strengthening

Use [`RestoresInput`][defs] on the conclusion of the invariant rule.
For each admitted combined input, split off any frame. On the
remaining part, every end of the first SC segment must be an exit
with its original world. A thread operation at the cut fails this
test. The condition alone promises no termination.

The [proof][proof] keeps the SC run effects. In total mode the
[repaired SC argument](run-effect-rules.md) gives the safety clause
directly through RA-C. In partial mode first-segment restoration
also preserves thread tokens. The output lockset can change, so
use the rule's lockset-free invariant. Frame the result before
transferring safety to RA. No additional segment test is needed
by the remaining typing rules, including inner effect transfer.

The [client][client] proves restoration for two serial returns,
applies the native partial rule, then refutes the strengthened
native typing for the equivalent fork/join, in both modes. Both
programs admit a concrete zero-cell input. The fork's child may
return any value according to its contract. The hypothetical
one at the join breaks the invariant. The [closed RA result](ra-standard-order.md)
shows the actual program returns the original cell in every
compatible current history.

The restoration test is sufficient. The necessity statement in
`typing_steps_iff` concerns enabling the entire unguarded rule.
It does not claim the test is necessary at a particular program.
Effects and open equations remain SC.

```lean
module
import Silmaril.SSA.RAInductiveOrder.Thms

open SSA SSA.RunEffects.TotalInvariant

example {j : SSA.Designated.Ref.CJudg T (SSA.Designated.SC.Std.eff ℕ)} (d : Der j) :
    RAInductiveOrder.Native (RAV.overT ℕ) j ∧ j.RSafe (RAV.overT ℕ) :=
  RAInductiveOrder.standard (RAV.overT ℕ) d
```

```sh
m=Silmaril.SSA.RAInductiveOrder.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/ra-inductive-order/Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RAInductiveOrder
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/RAInductiveOrder/Thms.lean
[defs]: ../../../../Silmaril/SSA/RAInductiveOrder/Defs.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RAInductiveOrder/Invariant.lean
[compat]: ../../../../Silmaril/SSA/KrishnaswamiDetRuns/Compatibility/Thms.lean
[client]: ../../../../tests/ssa/ra-inductive-order/Client.lean
