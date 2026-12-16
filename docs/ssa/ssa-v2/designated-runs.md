# Read-only invariance and direct SC typing with designated names

**Neel Krishnaswami** developed *ssa-v2*, the two readings of read-only
behaviour, and the proofs of the underlying SC laws. See the
[notice and third-party credits](../../../NOTICES/KrishnaswamiSSA/README.md).
These are new Silmaril results on the [indexed calculus](krishnaswami-designations.md)
at `311db28ddf11fee11b2e8cc2f9234134fc68839f`.
The earlier [segment proof](run-invariance.md) and [direct typing
theorem](run-typing.md) remain available on the guarded calculus.

## Which read-only premise restores the lockset?

The segment effect in K3 of `notes/concurrent/invariant-safety.md` §4
does. No restriction on the lockset dependence of either assertion is
needed. The [read-only API](../../../Silmaril/SSA/DesignatedRuns/ReadOnly/Thms.lean)
allows arbitrary designations of the choice action, location, thread
identifier and lock types.

```lean
module

import Silmaril.SSA.DesignatedRuns.Thms

namespace SSA.Designated.Ref

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
    {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : SC.EffSem I}
    (hW : NomSepAlg.W1 𝔸 W) : (scRuns T).RoInv Es :=
  DesignatedRuns.scRuns_roInv hW

end SSA.Designated.Ref
```

All theorems below are in `SSA.DesignatedRuns`.

* `validRuns_ro` strengthens an arbitrary run triple with preservation
  of the entry part. The full entry holding satisfies the assertion at
  the returned label, whose effect is read-only. The extra premises
  are `EffAt Es .ro L γ D c q` and `supp q.1 ⊆ D`. The original
  return and stop predicates can depend on known names.
* `validRuns_ro_frame` restores the joined part with W1 and an empty
  stop predicate. W1 says that a join's support is the union of the
  two supports. `scRuns_roInv` gives the original rule with arbitrary
  added and framed assertions and continuation effect. The proof reuses
  [segment extraction](../../../Silmaril/SSA/RunInvariance/Segment/Thms.lean)
  on the unchanged pool semantics.
* `effAt_ro_ret_iff` characterizes the segment premise on `ret x`
  exactly. The names of `x` must be known, the **entry holding itself**
  must satisfy the exit assertion, and the exit effect must have `ro`.
  The [client](../../../tests/ssa/designated-runs/Client.lean) rules out
  a singleton exit assertion requiring a different lockset.

Krishnaswami's L1 at `3aadfd55af317a76bfff68a017f9a9197a12ad3b`
starts with a different premise. The tree is below a return or bottom
in the pool order. Pool validity permits an existential choice of exit
lockset. L1 requires either the added assertion or every exit assertion
to be insensitive to that choice. His counterexample at a bare return
uses two different locksets. The characterization above explains why
that example cannot satisfy K3's segment premise.

## What a typing gives on runs

The [transfer criterion](../../../Silmaril/SSA/DesignatedRuns/Transfer/Thms.lean)
and [standard instance](../../../Silmaril/SSA/DesignatedRuns/Standard/Thms.lean)
apply to the indexed `CDerOn`. The typing induction adapts the cases of
Krishnaswami's `CDerOn.soundIn` to this distinct judgement type.

* `runs_iff` characterizes safety and effect soundness of all typings
  by [effect transfer](../../../Silmaril/SSA/DesignatedRuns/Transfer/Defs.lean)
  at derivable uses of the two inner equality rules. The proof uses
  `roInv` at either flag. `typing_iff` allows any moded relation
  with the applicable read-only clause. Both assume equivariance, no
  invention of names, W1, locality, valid specifications with freshness
  and the generator laws.
* `transfer_of_eqSem` uses a sound interpretation of inner equations
  that preserves effects. `transfer_std` uses equality at a type.
* `typing_std` allows all rules with the standard effects, valid
  action effects and typed input axioms. An axiom on two SC-valid
  terms must entail `TEqAt`. The generator laws then follow.
  Partial typings give run validity, total typings retain SC total
  safety, and both give the effect. The client uses both equality
  rules with the full calculus.

No converse from arbitrary run validity to tree safety is needed.
Krishnaswami's L2 transports safety along pool equality. It supplies
no effect transfer. The results here make no claim of unrestricted
lock exchange or effect preservation by outer equations.

## Source comparison and checks

The types used here are those of the designated release. At
`3aadfd55`, `ThrNames` groups the two name interpretations below
`ThrModel`. The K3 and inner equation proof files are unchanged.
The [comparison of run orders](comparisons/run-order-da1f1f58.md)
records L1, L2 and R3 separately. R3 compares loops under a growing
invariant and tree safety of both bodies. The nine RA file moves in
this interval change imports and documentation without changing the
declarations. These SC proofs need no RA premises.

```sh
lake build --wfail +Silmaril.SSA.DesignatedRuns.Thms
lake env lean -DwarningAsError=true tests/ssa/designated-runs/Client.lean
lake env lean -DwarningAsError=true tests/ssa/designated-runs/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.DesignatedRuns.Thms
make check CHECK_TARGETS=+Silmaril.SSA.DesignatedRuns.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```
