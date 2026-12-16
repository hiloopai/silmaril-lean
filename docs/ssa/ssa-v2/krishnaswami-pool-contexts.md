# Neel Krishnaswami’s typed CAS example and contextual pool equality

**Neel Krishnaswami** wrote *ssa-v2* and its proofs. Silmaril publishes
them with his permission at `9daa368d952fdf2143a269b7e345d5d424755cbb`.
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.
Silmaril supplied the headers, comparison and clients.

## What can the CAS program return?

[`casOnce`](../../../Silmaril/SSA/KrishnaswamiPoolContexts/RA/Atomic/StageExample/Defs.lean)
allocates a private cell initialized to 0, then allocates a shared
location initialized to 0 with the lock family for that cell. It
compares the shared location with 0, proposes 1 and returns the CAS
result. The annotation supplies the whole token.

Use [StageExample.Thms](../../../Silmaril/SSA/KrishnaswamiPoolContexts/RA/Atomic/StageExample/Thms.lean)
in `SSA.Designated.RAV.Atomic`.

| Theorem | What it proves |
| --- | --- |
| `casOnce_der` | A typing derivation in either mode, for any axiom family, using `CRuleD16.NoRoInv`. The rules exclude `roInv`, `eqEffectReg` and `eqEffectLab`. |
| `casOnce_run` | The [partial RA run triple](krishnaswami-run-triples.md#a-closed-program-on-the-atomic-machine) with empty initial heap part. The proof instantiates the axiom family with `False`. |
| `casOnce_returns` | For every history memory and starting view, the pool on `machW` cannot fault. Every exit returns success `inr ()` or the failure value `inl (num 1)`. |

Neither existence of an exit nor reachability of failure follows
from this specification. The proof uses the given memory as the
frame. The empty part is current at every view. The two possible
return forms contain no names, so the conclusion holds for the
actual result as well as its fresh representative.

[StageEff.Thms](../../../Silmaril/SSA/KrishnaswamiPoolContexts/RA/Atomic/StageEff/Thms.lean)
supplies `aEff`. Its effects are the predicate flags `Fx`, and
each model action gets only `nb`. This is an algebra for the derivation.
Its flags alone give no operational termination proof.
`effAlg_one_ne_joinT` rules out a singleton effect carrier in a context
with a thread-id term by testing `nb`.

```lean
module
import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample.Thms

namespace SSA.Designated.RAV.Atomic
open _root_.SSA.RAV _root_.SSA.RAV.Atomic
open scoped ProdAlg

-- Every exit on the failure branch reports 1. No assumption on the starting memory or view.
example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {m m' : Mem 𝔸} {V V' : RA.View 𝔸}
    {B : Finset 𝔸} {v : Val 𝔸}
    (h : RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den PUnit.unit)), Views.init V)
      m B (Sum.inl v) V' m') : v = .num 1 := by
  rcases (casOnce_returns m V).2 B (Sum.inl v) V' m' h with hs | hf
  · cases hs
  · exact Sum.inl.inj hf

end SSA.Designated.RAV.Atomic
```

## What can a typed SC context observe?

[`SSA.Machine.outPlus`](../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolAdequacyR/Defs.lean)
has type `Option (Set (Option (Option (Res 𝔸 (X × W)))))`.
Read it from the outside in.

| Observation | Meaning |
| --- | --- |
| Outer `none` | Fault |
| `none` in the returned set | A run can block |
| `some none` in the set | A run can diverge |
| `some (some o)` in the set | A run can exit with nominal result and state `o` |

[`SSA.Pool.blocked_closed_iff_stuckAt`](../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolClosedStuck/Thms.lean)
relates blocking under the scheduler to a reachable stuck configuration.
It needs a safe, fault-free closed start, a fitting frame, sufficient
known names, equivariance and nonblocking model actions. With the
[hole substitution theorem](../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolHolesR/Thms.lean),
[`SSA.Pool.Fill.ctxEqR`](../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolAdequacyR/Thms.lean)
gives equality of these observations in every well-typed context
with compatible frame and enough known names. `Fill.ctxLeR` gives
the one-way comparison.

### Starting from a region equation

The [region theorems](../../../Silmaril/SSA/KrishnaswamiPoolContexts/Conc/EqPoolHolesR/Thms.lean)
use a model with W1, equivariant local actions and no invention.
Contextual conclusions also require a nonempty formula type and no
blocked model action. For derivations, supply valid lifted ordinary
specifications, `ActValid` and axioms sound for equality at a type.

| Evidence | Entry point | Additional premises |
| --- | --- | --- |
| Both endpoint validities and pool equality on runs | `SSA.Designated.SC.PoolEqAtR.ctxEqR` | No derivation needed |
| Region derivation at flag `false` | `SSA.Lockset.Ref.CDerOn.ctxEqR_inner` | Any rule set |
| Region derivation at flag `true` | `SSA.Lockset.Ref.CDerOn.ctxEqR_thr` | Satisfaction of the full law table, soundness of the deterministic choice rule and unrestricted uniformity when the respective rule is enabled |

The last row is conditional. [Fourteen thread laws](krishnaswami-run-triples.md#sc-pool-equality-on-runs)
leave out the double-acquisition swap. [Loop uniformity](../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifEqR/Thms.lean)
supplies `EqSem.poolR_unifN` and `CEqLab.fixUnif_poolR` for a pure
map preserving the invariant’s known names. This discharges the
restricted rule. It does not supply unrestricted `Unif`.

The [next release](krishnaswami-pool-laws-r.md) gives the run versions
of the SC and RA context theorems and a typed counterexample to full
satisfaction of this law table in the standard model.

In the [standard model](../../../Silmaril/SSA/KrishnaswamiPoolContexts/Std/EqPoolHolesR/Thms.lean),
`SSA.Designated.SC.Std.CEq.ctxEqR_std_inner` needs only the derivation.
`prog3_ctxEqR` equates allocation, read and free of a cell initialized
to 7 with immediate return of 7. The [client](../../../tests/ssa/krishnaswami/PoolContexts.lean)
uses the contextual statement in reverse.

## Source correspondence and verification

Since [the run triples](krishnaswami-run-triples.md), `7141b60` adds
five SC pool modules, `fa763a3` lifts these proofs to region derivations
and `9daa368` adds the atomic effect algebra and example. See the
[path and hash table](delta-pool-contexts.tsv). For public names use
the exact [record entries](erasure-records.tsv), then the longest component
prefix in [the name table](pool-contexts-names.tsv), then the
[preceding mappings](krishnaswami-run-triples.md#source-correspondence-and-verification).

The Lean tree is `87c3985c60f9415228921b4948e3b97c008c63ca` and the
notes tree is `cc87e253d6891b2d13d16a70d26bc64737c5e440`. The release
adds 79 public declarations and preserves earlier names. The
comparison covers 796 imports, 20,387 public types (12,548 explicit
theorems) and 3,030 non-proof values. It uses structural or kernel
definitional equality after name and record conversion. It excludes
proof-term identity and generated helpers. Three parser descriptors
are exercised through notation.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiPoolContexts.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiPoolContexts.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolContexts.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 802 \
  KrishnaswamiPoolContexts KrishnaswamiRunTriples KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
