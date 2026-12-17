# Deriving the heap example without read-only invariance

**Neel Krishnaswami** derives the equation between allocating a cell
holding 7, reading it, freeing it and returning the value, and simply
returning 7. The equation is available at **either flag** with the
read-only invariant rule disabled.

This is the change to *ssa-v2* at
`159258dd064e7c4fbffc2023d795a84327b6c3e7`, retained at
`014e1d3abdbd796da37553646f2c993516745ff8`. The latter revision also
shares proofs between threadwise safety and validity on runs. See
`notes/concurrent/refinement.md` §4.15, rows 6–7 and the discussion
of shared stage 1 proofs. The [notice][notice] gives the credit and
source trees.

## Which rule set does the example need?

`SSA.Ref.CRuleD16.NoDetRo c` is `c.NoDet ∧ c ≠ .roInv`. It excludes
`.eqEffectReg`, `.eqEffectLab`, `.det`, `.fixUnif` and `.roInv`.
It permits `.fixUnifN`. The names below are relative to
`SSA.V014e1d3a`. The calculus is still `SSA.RunOrder.Ref.CDerOn`.

| Entry point | What changes |
| --- | --- |
| [`Ref.CDerOn.joinObs`, `forkObs`, `exit`][rules] | In either mode it suffices that `R false` **includes** every rule in `NoDetRo`. Additional rules are allowed. All term, typing and assertion premises remain. |
| [`SC.Std.freeExit_der`, `readFree_der`, `prog3'_der`, `exit7_der`][example] | Four partial typings with permissions set to `NoDetRo` at both flags. |
| `SC.Std.prog3_eq_noRo b` | Use the typed read law under allocation, then the allocate/free law. No thread law or semantic invariance premise is needed. |
| `SC.Std.prog3_eq b` | The original `NoDet` statement. The inclusion `fun _ _ h => h.1` lifts the new derivation to the old rule set. |

```lean
module
import Silmaril.SSA.KrishnaswamiSharedRuns.Std.EqExample.Thms

open SSA.Designated.SC.Std

example (b : Bool) :
    SSA.RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ)
      (fun _ => SSA.Ref.CRuleD16.NoDetRo)
      (.eqReg b lty7 prog3 exit7 (SSA.Designated.Ref.obsA (thr ℕ) [] ⊤ ∅)) :=
  SSA.V014e1d3a.SC.Std.prog3_eq_noRo b
```

The [client][client] applies [`CEq.sound_std_order_laws`][laws].
Its three guards are vacuous because this rule set excludes
`.det`, `.fixUnif` and `.roInv`. The
[standard converse](krishnaswami-sound-order-converse.md) also
permits `.det` if it is needed in another derivation.

In the author’s `SC/Std/EqPoolHolesRuns.lean`, the same exclusions
discharge the premises of `CEq.ctxEqR_std_order_laws` for the example.
`prog3_ctxEqR_order_laws` no longer takes `hRoT`. The references to
that premise in `notes/concurrent/theorems.md` and `total-runs.md`
describe the earlier signature. Import the
[contextual equality module](comparisons/krishnaswami-shared-contexts.md)
for both versions. See also the [all-rules result for derived
equations](comparisons/standard-closed-runs.md), which works even
though the total read-only premise fails for arbitrary semantic
typings at natural-number names.

## Shared proofs and the deadlock premise

At `014e1d3a`, Krishnaswami keeps the statement of the scheduler
deadlock equivalence (P5) but obtains both directions from
`(Rel.init …).toRuns`. The no-fault premise is unused.
Silmaril’s [`SC.Pool.blocked_closed_iff_stuckAt_of_safeD`][deadlock]
omits it. Assume an equivariant machine with no blocking base action,
threadwise safety with empty stop post, a fitting singleton start,
the token domain in the reservation, and a known main thread.
Then reachable scheduler blocking is equivalent to pool stuckness
beside the stationary frame. No extra support bound on the frame or
owned part is required. The [validity-on-runs version][runs] has its
own support premises.

| Author change | What the [public umbrella][api] reuses |
| --- | --- |
| Move the finite deadlock relation, equivariance, main-thread and first-step lemmas to `PoolClosedStuckRuns`. | The original `PoolDeadN` and `MainOk`. The run relation supplies `RelRuns.settle`, `run_reaches` and `not_enabled`. The old threadwise helpers stay available. |
| Move `forkFirst_totT` and `forkPast_totT` to `PoolLawGoals`. | The total triple alone supplies the side condition. Krishnaswami now takes the triple from the first projection of the typing. |
| Move `AgreeAtAll` and the stronger observation lemma to `LawAgree`. | Agreement at every supported input implies agreement under either safety or the immediate-fault test. The conversion to pool equality stays separate. |
| Share `Cfg.setThr_comm` in `PoolClosed`. Remove `names_safe_sub`, `FJThr.trun_down` and `trun_up` from `PoolChildRun`. | Silmaril already has one commutation lemma. The fork proof uses `trun_down_sound` and `trun_up_sound`. Earlier public helpers remain available. |

Two distinctions still matter. The conversion from `Fill.Has` to `Fill.HasRuns`
assumes the hole postconditions grow with the reservation. The old
`Holed.leR` has no such premise. Also `GoodQ.step` tracks the token
table used at stop, while `Step.safeDTF` tracks totality.

## Verification

The [file table](delta-shared-runs.tsv) gives SHA-256 hashes for
the two commits’ combined change, including the layout and notes.
The [name table](shared-runs-names.tsv) gives the public owner of
each selected declaration. The earlier standard examples retain their
owners and signatures. Krishnaswami changed their permission proofs
by one projection. Reused statements keep their Silmaril proofs.

The comparison (17 December 2026) checked 63 types and four definition
values against the pinned Lean 4.34.0 build after translating names
and unfolding the generated decision helper. It includes the constructors
and recursor of `PoolDeadN`. The comparison excludes theorem bodies.
The [audit][audit] checks public ownership and transitive axioms.

```sh
m=Silmaril.SSA.KrishnaswamiSharedRuns.Thms
targets="+$m +Silmaril.SSA.KrishnaswamiForkRuns.Std.SoundRunsOrderLaws.Thms"
for stem in Example ExampleLock LeTEq UnitDeadlock UnitPred; do
  targets="$targets +Silmaril.SSA.KrishnaswamiRunOrder.Std.$stem.Thms"
done
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/SharedRuns.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/SharedRunsAudit.lean
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#effects-on-sc-runs
[api]: ../../../Silmaril/SSA/KrishnaswamiSharedRuns/Thms.lean
[rules]: ../../../Silmaril/SSA/KrishnaswamiSharedRuns/Conc/AssnLaws/Thms.lean
[example]: ../../../Silmaril/SSA/KrishnaswamiSharedRuns/Std/EqExample/Thms.lean
[deadlock]: ../../../Silmaril/SSA/KrishnaswamiSharedRuns/Thread/PoolClosedStuck/Thms.lean
[runs]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolClosedStuckRuns/Thms.lean
[laws]: ../../../Silmaril/SSA/KrishnaswamiForkRuns/Std/SoundRunsOrderLaws/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/SharedRuns.lean
[audit]: ../../../tests/ssa/krishnaswami/SharedRunsAudit.lean
