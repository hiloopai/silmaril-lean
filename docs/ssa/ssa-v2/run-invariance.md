# Read-only invariance on SC pool runs

**Neel Krishnaswami** developed *ssa-v2*, its SC pool semantics and the
read-only effect used here. These are new Silmaril proofs for the open
`roInv` clause in his `notes/concurrent/invariant-safety.md` §4 (K3),
revision `1df3cb17934d33043540b19d20eeca6dc938c1b3`. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the original
pin, permission and third-party credits. The imported proofs and interfaces
are unchanged.

<a id="the-k3-safety-clause-holds"></a>

## K3 with segment effects

This proof uses the segment effect of the pinned calculus.
[Decision 69](comparisons/partial-locksets.md) at `259dd308` selects a
premise for the order-based partial rule. There the added assertion
`F'` must ignore the lockset. Total mode continues to track it.

With [W1](../../../Silmaril/SSA/Krishnaswami/Run/Defs/Defs.lean)
(the support of a join is the union of the supports), the
[run relation](krishnaswami-run-safety.md) satisfies
[`SafeRel.RoInv`](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/EffRo/Defs.lean)
for any effect semantics `Es`.

```lean
module

import Silmaril.SSA.RunInvariance.Thms

namespace SSA.Guarded.Ref

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Es : SC.EffSem I}
    (hW : NomSepAlg.W1 𝔸 W) : (scRuns T).RoInv Es :=
  RunInvariance.scRuns_roInv hW

end SSA.Guarded.Ref
```

Given run validity of a region from `P` to `L`, its effect clause
`CEffReg Es L r P δ`, and `δ.ro`, the same region is valid from
`(P ∧ F') ∗ F` to `((L ∧ F') ∗ F).seq φ` for arbitrary assertions
`F'`, `F` and continuation effect `φ`.

The lockset matters. A pool part consists of a machine state and thread
tokens. A calculus holding adds an obligation token. The ordinary
[`postP`](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/Valid/Defs.lean)
allows an existential choice of exit lockset. Knowing only that the pool
part is unchanged would leave that choice unresolved. The read-only
[`postE`](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/EffValid/Defs.lean)
in Krishnaswami's `EffAt.ro_ends` gives the exit assertion **at the
original obligation token**. Thus `L` and `F'` can both inspect the
lockset. W1 permits the split of the supported entry holding and the
[pool frame rule](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidFrame/Thms.lean)
restores the frame. No unique returned value is required.
The [order-based rule and client](designated-runs.md#decision-69-for-partial-mode)
use `c ≤ ret x` or `c ≤ ⊥` at each input. That comparison alone
leaves the lockset witness unresolved.

## How a return on a run determines a segment exit

A [pool triple](krishnaswami-validity.md) quantifies over environments,
starting states and all reachable states. The [segment
interface](../../../Silmaril/SSA/Krishnaswami/Thread/Ends/Defs.lean)
describes ends of the first segment of one tree. `M.EndsIn Q D c p.1`
says that every such end is a return satisfying `Q`. It rules out an end
at a thread instruction, including `stop`. It does not require an end.

Start the pool of one thread with part `p` and at least the names `D`.
On any finite run, every outbox entry belongs to that thread. If it
contains `(x, r)` at pool knowledge `D'`, then

* `r.2 = p.2` (the thread tokens),
* there is a set `K` with `D ⊆ K ⊆ D'`,
* `M.SegEnd D (Tree.cut c) p.1 K (Sum.inl x) r.1` and `(x, r.1) ∈ Q K`.

The [proof](../../../Silmaril/Proofs/SSA/RunInvariance/Segment.lean)
maintains the remaining segment specification at each live entry and the
return clause at each outbox entry. A base action supplies both joins and
the freshness needed for a segment step. The pool learns at least the names
that step adds. An environment move leaves the live threads unchanged and
can remove outbox entries. The argument needs neither tree safety nor a
validity premise to identify the exit.

## Using the result

All names below are in `SSA.RunInvariance`. The [public
header](../../../Silmaril/SSA/RunInvariance/Thms.lean) imports these APIs.

| Header | Theorem | Conclusion |
| --- | --- | --- |
| [Segment](../../../Silmaril/SSA/RunInvariance/Segment/Thms.lean) | `reach_out_segEnd` | Extract the thread id, tokens and segment witness from reachability. |
| | `validRuns_segment` | Add that witness to an arbitrary `Pool.ValidRuns` triple. Keep its original post at `D'` and its stop predicate. |
| | `validRuns_of_ends` | For monotone `Q`, add `Q D'` and token equality using `Machine.endsPost`. |
| [ReadOnly](../../../Silmaril/SSA/RunInvariance/ReadOnly/Thms.lean) | `validRuns_ro` | With `EffAt Es .ro L γ D c q` and `supp q.1 ⊆ D`, add `r = q.1`, `q ∈ L.at γ x` and `(L.fx x).ro`. |
| | `validRuns_ro_frame` | With W1, empty stop predicate and `Join q.1 f pf`, the framed result restores `pf`. The original post holds on `(x, q.1)`. |

The original return and stop predicates may depend arbitrarily on known
names. A separate segment predicate can depend on names too. Even a bare
return ends its segment at `D` while the pool may start with more names.
Use the witness at `K` unless the added fact persists at `D'`.

## Typed regions and labels

The [calculus API](../../../Silmaril/SSA/RunInvariance/Calculus/Thms.lean)
specializes Krishnaswami's
[`CDerOn.soundRuns`](../../../Silmaril/SSA/KrishnaswamiRunSafety/Conc/SoundRuns/Thms.lean).
Pass `fun _ _ => RunInvariance.scRuns_roInv hW` as its `hRo` argument.
The other hypotheses of that theorem are unchanged.

* `semIn_runs` admits `roInv` at both flags. It assumes action
  equivariance, no invention, W1, locality, valid specifications with
  their freshness conditions, and `EffGens`. It excludes only
  `R false .eqEffectReg` and `R false .eqEffectLab`. This discharges
  the separate condition about transfer from runs to SC and uses
  `EqSem.ofSafe` for both flags.
* `reg_validRuns` and `lab_validRuns` give **both** run validity and
  the semantic effect under those same hypotheses. The partial mode
  uses the run relation. The total mode retains SC total safety and
  then forgets to partial run validity. The client applies the actual
  partial `CDerOn.roInv` constructor and separately extracts the
  entry holding at every exit of a typed read-only region.
* `semIn_runs_of_sem` gives a second route when an SC meaning is
  already known. Composing it with
  [`CDerOn.sound`](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/Sound/Thms.lean)
  permits effect equality under that theorem's rule-specific hypotheses
  on the equality semantics. This route uses SC soundness of the
  derivation. It proves no converse from arbitrary run validity to
  tree safety.

The [direct typing extension](run-typing.md) admits both effect-equality
rules under a precise inner transfer condition, discharged for the
standard effects and typed input axioms.

## Reproduce

The [client](../../../tests/ssa/run-invariance/Client.lean) uses only the
public header. The [audit](../../../tests/ssa/run-invariance/Audit.lean)
checks every declaration in both module trees and follows its transitive
dependencies through private proof bodies.

```sh
lake build --wfail +Silmaril.SSA.RunInvariance.Thms
lake env lean -DwarningAsError=true tests/ssa/run-invariance/Client.lean
lake env lean -DwarningAsError=true tests/ssa/run-invariance/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.RunInvariance.Thms
make check CHECK_TARGETS=+Silmaril.SSA.RunInvariance.Thms
```
