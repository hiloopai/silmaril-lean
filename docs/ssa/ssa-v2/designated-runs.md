# Read-only invariance and direct SC typing with designated names

**Neel Krishnaswami** developed *ssa-v2*, the two readings of read-only
behaviour, and the proofs of the underlying SC laws. See the
[notice and third-party credits](../../../NOTICES/KrishnaswamiSSA/README.md).
These are new Silmaril results on the [indexed calculus](krishnaswami-designations.md)
at `311db28ddf11fee11b2e8cc2f9234134fc68839f`.
The earlier [segment proof](run-invariance.md) and [direct typing
theorem](run-typing.md) remain available on the guarded calculus.

<a id="which-read-only-premise-restores-the-lockset"></a>

## K3 with segment effects

For K3 of `notes/concurrent/invariant-safety.md` §4, the pinned
[`SafeRel.RoInv`](../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/EffRo/Defs.lean)
assumes run validity, `CEffReg Es L r P δ` and `δ.ro`. This segment
effect puts each exit in `L` at the entry token. Both `L` and the
added assertion `F'` may inspect its lockset.
[Decision 69](comparisons/partial-locksets.md) governs a different
partial rule, where read-only behaviour is expressed by the run order.
The [segment API](../../../Silmaril/SSA/DesignatedRuns/ReadOnly/Thms.lean)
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

The following segment results are in `SSA.DesignatedRuns`.

* `validRuns_ro` strengthens an arbitrary run triple with preservation
  of the entry part. The full entry holding satisfies the assertion at
  the returned label, whose effect is read-only. The extra premises
  are `EffAt Es .ro L γ D c q` and `supp q.1 ⊆ D`. The original
  return and stop predicates can depend on known names.
* `validRuns_ro_frame` restores the joined part with W1 and an empty
  stop predicate. W1 says that a join's support is the union of the
  two supports. `scRuns_roInv` gives the segment rule with arbitrary
  added and framed assertions and continuation effect. The proof reuses
  [segment extraction](../../../Silmaril/SSA/RunInvariance/Segment/Thms.lean)
  on the unchanged pool semantics.
* `effAt_ro_ret_iff` characterizes the segment premise on `ret x`
  exactly. The names of `x` must be known, the **entry holding itself**
  must satisfy the exit assertion, and the exit effect must have `ro`.
  The [client](../../../tests/ssa/designated-runs/Client.lean) rules out
  a singleton exit assertion requiring a different lockset.

## Decision 69 for partial mode

Krishnaswami's [L1](../../../Silmaril/SSA/KrishnaswamiErasure/Conc/RoRuns/Thms.lean)
at `3aadfd55af317a76bfff68a017f9a9197a12ad3b`
assumes W1, run validity and a comparison below a return
or bottom at every supported input. The order sees the pool part.
The partial post accepts **some** exit lockset. L1 applies if either
`F'` or every exit assertion of `L` ignores the lockset. Without a
compatibility condition, even a bare return admits conflicting entry
and exit locksets. The segment premise above rules out that example.

In `notes/lab-assertions-fork.md` §9, decision 69 at
`259dd30857d2f9188fbfc7e00497ddec75556af3` chooses the **first**
alternative for the partial rule. Require `hF' : ∀ γ, NoLockset (F'.sat γ)`.
Changing only the token's lockset must preserve `F'`. There is no
such restriction on `L` or on the separating frame `F`.
The [order client](../../../tests/ssa/designated-runs/Order.lean)
applies `scRuns_roInv_leRet hW (Or.inl hF') hv hro φ` in
`SSA.Designated.Ref` and tests the
distinction between fixing a token level and fixing an exact lockset.
The decision leaves total mode unchanged because it tracks the lockset.

At `259dd308` only the plan changed. The pinned
[`CDer.roInv`](../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Rules/Thms.lean)
asks for `𝓔.pred .ro ε` and accepts arbitrary `F'` in both modes.
The typing results below interpret effects on segments. L1 proves the
order-based safety step only.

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
* `typing_std` allows all pinned rules with the standard segment
  effects, valid action effects and typed input axioms. An axiom on two SC-valid
  terms must entail `TEqAt`. The generator laws then follow.
  Partial typings give run validity, total typings retain SC total
  safety, and both give the effect. The client uses both equality
  rules with the full calculus.

The [extension to lifted operation specifications](specified-runs.md)
uses `DesignatedRuns.typing_step`. It takes semantic premises at a
single rule, so an exchanged continuation frame can be handled without
adding a syntactic rule of consequence.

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
lake build --wfail +Silmaril.SSA.DesignatedRuns.Thms +Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms
lake env lean -DwarningAsError=true tests/ssa/designated-runs/Client.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/designated-runs/Order.lean
lake env lean -DwarningAsError=true tests/ssa/designated-runs/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.DesignatedRuns.Thms
make check CHECK_TARGETS=+Silmaril.SSA.DesignatedRuns.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```
