# Closed programs and standard pool laws on runs

[**Neel Krishnaswami**][credit] proves (T3) for programs with holes
typed on runs in *ssa-v2*, `notes/concurrent/theorems.md` and
`notes/concurrent/refinement.md` §§4.13 (R8), 4.15 (rows 6–7),
at `990f4482dfe327f5a27021e26ae4f34469b577f9`.
At either equation flag, filling a region hole with either side of a
derived equation gives the same nominal exits, possible divergence
and possible deadlock. He applies simultaneous soundness on runs
under the rule hypotheses below.

**For an arbitrary standard derivation**, use
[Silmaril’s separate region and label corollaries](standard-closed-runs.md).
They use Krishnaswami’s exact hole grammar and require no rule exclusions.
For the author’s conditional proof and its components, import
[`Silmaril.SSA.KrishnaswamiClosedRuns.Thms`][root].

## Apply the author’s theorem

The [four theorems][api] from `lean/SSA/SC/Std/EqPoolHolesRuns.lean`
live in `SSA.V4b3f8f5b.SC.Std`. All conclude
`SSA.V4b3f8f5b.SC.Pool.Fill.CtxEqRuns`. Each rule check ranges
over **both flags**, even when the equation fixes one flag.

| Entry point | Evidence |
| --- | --- |
| `CEq.ctxEqR_std_order` | Region derivation at either flag. For each enabled rule, supply the corresponding check for `law`, `det`, `fixUnif` or `roInv`. |
| `CEq.ctxEqR_std_order_laws` | Same derivation. Krishnaswami’s standard law proof supplies the first check. |
| `prog3_ctxEqR_order` | The four checks and inclusion of `CRuleD16.NoDet` in the chosen rules at both flags. |
| `prog3_ctxEqR_order_laws` | Only total read-only invariance. `NoDet` admits `roInv` and excludes `det`, `fixUnif` and both effect transfer rules. |

The [import client][client] jumps with seven using the first of two
identical labels. It proves the precondition holds at the empty heap,
derives the equation at either flag, and applies the second row.
It enables every rule except `fixUnif` and `roInv`. Silmaril’s
[standard converse](../krishnaswami-det-order.md) supplies the
determinacy check.

**Total read-only invariance fails** in the standard model with
natural-number names (`StandardClosedRuns.not_total_roInv`). The
last row therefore cannot establish the result there.
[Krishnaswami’s later proof](krishnaswami-shared-contexts.md)
uses fewer rules and needs no invariant premise. Alternatively, use
`StandardClosedRuns.prog3_context` to obtain the same conclusion
from the derivation. `prog3_outPlus` computes the sole scheduler
result in every heap.

```lean
module
import Silmaril.SSA.KrishnaswamiClosedRuns.Thms

open SSA SSA.Designated.SC.Std

example (b : Bool) :
    V4b3f8f5b.SC.EqSemRuns.SatOrder (poolEqRuns ℕ) (eff ℕ) (ax ℕ) b ∧
      V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns ℕ) :=
  ⟨V4b3f8f5b.SC.Std.satOrder_std_laws b, V4b3f8f5b.SC.Std.detSoundOrder⟩
```

## Proof and release index

| Source in `lean/SSA/SC/` | What to import or check |
| --- | --- |
| `Thread/PoolClosed2` through `PoolClosed6`, `PoolClosedStuckRuns`, `PoolAdequacy` | [Scheduler simulation, fault exclusion and single observations](krishnaswami-closed-runs.md). |
| `Thread/PoolHolesRuns`, `PoolAdequacyR` | [Substitution and extended outcomes](krishnaswami-closed-contexts.md). The author and independent grammars have different bind and loop premises. |
| `Conc/EqPoolHolesRuns`, `Std/EqPoolHolesRuns` | [General region theorem][conc] and [standard application][api]. |
| `Conc/EffOrderGen` | [Nonblocking acquisition of a whole lock](../krishnaswami-acquire-full.md). |
| `Thread/EffRConv`, `Conc/DetOrder`, `Std/DetOrder` | [The converse premise and the choice rule](../krishnaswami-det-order.md). |
| `Std/SoundRunsOrderLaws` | [Combine the proved laws with the conditional converse](../krishnaswami-sound-order-converse.md). |

This increment covers the changes to Lean files since
`e04d168ec2635047a28e811ac3a9ae083c458cab`. Six topics are new and
ten changed. The seventeenth file, `lean/SSA/SC.lean`, adds the six
imports. Silmaril’s umbrella collects the **increment** and its
dependencies. It also exposes the independently proved standard
converse in `Std.DetConv`. Earlier releases keep their own headers.

For the general thread and concurrent results, import
[`Silmaril.SSA.KrishnaswamiClosedRuns.Conc.Thms`][generic]. It
checks the two exclusions from `lean/SSA/SC.lean`, `SSA.RAV.Over`
and `SSA.RA.View`. The standard heap import exposes both through
earlier libraries. The four standard theorems apply only to SC.

The [closed scheduler][d1], [context][d2], [converse][d3] and
[remaining files][d4] indexes give source paths, digests and public
headers. The namespace `SSA.V4b3f8f5b` denotes the interpretation
with inductive determinacy. The version prefix stays fixed across
these additions. Silmaril adapted names and layout and checked the
clients on 17 December 2026.

```sh
m=Silmaril.SSA.KrishnaswamiClosedRuns.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/ClosedOrder.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 17 KrishnaswamiClosedRuns
```

The audit counts 16 author topics and `Std.DetConv`. It includes
private proof dependencies.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thms.lean
[api]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Std/EqPoolHolesRuns/Thms.lean
[generic]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Conc/Thms.lean
[conc]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Conc/EqPoolHolesRuns/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/ClosedOrder.lean
[d1]: ../delta-closed-runs.tsv
[d2]: ../delta-closed-contexts.tsv
[d3]: ../delta-det-order.tsv
[d4]: ../delta-closed-order.tsv
