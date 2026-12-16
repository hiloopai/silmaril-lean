# Direct SC typing with effect equality

**Neel Krishnaswami** developed *ssa-v2*, the guarded calculus, the SC
run relation, equality at a type, and the original soundness proof.
See the [notice and third-party credits](../../../NOTICES/KrishnaswamiSSA/README.md)
and the [K3 release](krishnaswami-run-safety.md) at
`1df3cb17934d33043540b19d20eeca6dc938c1b3`.
This extension adapts the typing cases of his `SC/Conc/Sound.lean`.
The characterization and the direct typing theorem below are new.

## Can a partial typing use both effect equality and read-only invariance?

Yes. For the standard segment effects, **every derivable region or label
typing** is sound under the model and input hypotheses below. The partial
mode gives validity on runs. The total mode retains SC total safety.
Both give the effect clause. This result covers all rules of the pinned
calculus. [Decision 69](comparisons/partial-locksets.md) requires the
added assertion to ignore the lockset when partial read-only behaviour
is defined by run order. The [order-based safety proof](designated-runs.md#decision-69-for-partial-mode)
does not establish typing soundness with a replacement effect semantics.

The [public client](../../../tests/ssa/run-typing/Client.lean) applies
`CDer.eqEffectReg`, then `CDer.roInv`, and separately `CDer.eqEffectLab`.
Use `cDer_iff_on.mp` for a full derivation, or supply a restricted
`CDerOn` derivation directly.

```lean
module

import Silmaril.SSA.RunTyping.Thms

#check SSA.RunTyping.runs_iff
#check SSA.RunTyping.typing_std
```

## Which transfer is necessary?

An effect-equality step starts with a typing of the left term, an **inner**
equation (flag `false`), and a partial typing of the right term.
[Transfer](../../../Silmaril/SSA/RunTyping/Transfer/Defs.lean)
asks that the right term's semantic effect hold on the left, only when
the rule is enabled and all three premises are derivable. For labels the
two input types must agree after erasing their effects.

* [`typing_iff`](../../../Silmaril/SSA/RunTyping/Transfer/Thms.lean)
  proves that this condition is necessary and sufficient for soundness
  of all typings, including their effects, in any moded safety relation
  satisfying the applicable read-only clause. Necessity applies the
  actual effect-equality constructors. Sufficiency inducts on the
  derivation. At effect equality the first premise retains safety in
  its own mode. Only the effect crosses the equation.
* `runs_iff` specializes the characterization using the
  [segment proof](run-invariance.md) at the partial mode and
  Krishnaswami's `scTot_roInv` at the total mode, for either flag.
  Both characterizations use equivariance, no invention, W1, local
  actions, valid specifications with their freshness conditions and
  the effect generator laws.
* [`transfer_of_eqSem`](../../../Silmaril/SSA/RunTyping/Standard/Thms.lean)
  discharges transfer using an equality semantics that validates inner
  equations and preserves effects (`KeepsEff`).
* `transfer_std` and `typing_std` use Krishnaswami's
  [inner equation soundness](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/EqTEqSound/Thms.lean)
  and [effect preservation at a type](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/EqTEqEff/Thms.lean).
  Besides the machine and specification conditions above, the algebra
  must satisfy `ActValid`. Each input axiom on two SC-valid regions
  must give equality at the type (`TEqAt`). The generator laws then
  follow for `EffSem.std`.

The typing induction never converts arbitrary run validity to SC safety.
The standard instance uses SC soundness for inner equations. No theorem
here interprets outer equations, licenses unrestricted lock exchange,
or infers effect transfer from observations. In particular the library
has a [counterexample to effect preservation by pool equality](../../../Silmaril/SSA/KrishnaswamiGuarded/Std/EqPoolNoEff/Thms.lean).

In the earlier interpreted calculus, the [guarded equation
proof](comparisons/guarded-equations.md) uses a share condition for
exchange and compares five observations. The transfer criterion here
concerns the inner equations of the guarded calculus.

The [designated calculus](designated-runs.md) has its own typing
judgement indexed by the chosen signature names. The same criterion
applies there, with a characterization of read-only returns.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.RunTyping.Thms
lake env lean -DwarningAsError=true tests/ssa/run-typing/Client.lean
lake env lean -DwarningAsError=true tests/ssa/run-typing/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.RunTyping.Thms
make check CHECK_TARGETS=+Silmaril.SSA.RunTyping.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```
