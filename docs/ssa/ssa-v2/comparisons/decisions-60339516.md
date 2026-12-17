# SC judgements after decisions 72–75

**The standard soundness theorem on runs now checks only unrestricted
uniformity.** In [Neel Krishnaswami’s][credit] *ssa-v2* at
`60339516e2b6f1faa0aac140207081adfca4c53e`, a read-only invariant
rule concludes a **partial** typing. Whole-share acquisition promises
nonblocking. Total typing in the theorem still uses threadwise
safety. Two new interpretations of totality have separate theorems.

The names in the source column below are Krishnaswami’s, relative to
`SSA`. For the public library, use the **version in the linked guide**.
The [name map at `945d6214`][switch] predates the rule and effect
changes. The [current ledger][current] indexes subsequent imports.

## What does a derivation prove?

| Decision in `lab-assertions-fork.md` §9 | Lean at `60339516` | Comparison with earlier public proofs |
| --- | --- | --- |
| 72(a,d) · Judgements on runs | Partial validity and effects on the order of runs. Both flags of standard equality compare five observations. Discard needs a bound by a return. | [Earlier names][switch] and [total read-only return bound](../current.md#from-totality-to-read-only-discard). A partial read-only tree may refine bottom. |
| 72(b) · Either flag for effect transfer | `CDer.eqEffectReg` and `.eqEffectLab` still take an equation at `false`, a typing of the receiver at the requested mode, and a partial typing of the donor. Labels also require `M₀.set Fx.none = M.set Fx.none` for the two input records. | [Silmaril’s extension](run-effect-rules.md) distinguishes partial subsumption from total transfer that retains the receiver typing. |
| 72(c) · Whole-lock acquisition | Since `ff77e904`, `CEffAlg.pred_acquire1` bounds the tags by `Fx.nbOnly`. The standard algebra gives exactly this effect. The RA atomic stage still assigns `Fx.none`. | [Krishnaswami’s earlier semantic rule](../krishnaswami-acquire-full.md) proved nonblocking before the standard generator promised it. A proper share can block. |
| 73 · Totality below a witness | The new `Ref.scTotBelow` and alternative `Ref.scTotCl` are separate safety relations. The default still uses `scTot`. | [Closed total triples](total-runs.md) and [witness comparison](#when-can-a-total-witness-depend-on-the-input). |
| 74 · Read-only invariance | Since `ddf4dcc1`, `CDer.roInv` takes and gives partial typing and requires `F'.LocksetFree`. Forgetting a total typing permits partial strengthening. | [G1](total-invariant-on-runs.md) explains why unrestricted total transfer and the former total rule cannot both preserve the old meaning. |
| 75 · Determinacy | The inductive `SC.Pool.DetR` is the chosen predicate. | [Generic reversal and the heap comparison](../current.md#two-definitions-of-determinacy). Equivalence to a single deterministic bound on the heap is a separate theorem. |

For a rule set `R`, the remaining guard in `SC.Std.CDerOn.sound_std`
and `SC.Std.CEq.sound_std` is
`∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif`. It also appears in
`RAV.sound_ra_std` and the two standard RA triples. The partial RA
interpretation here is validity on SC runs through erasure.
Removing the total invariant rule discharges no claim about
unrestricted semantic uniformity.

**Segment effects have different premises.** At `ff77e904` the
historical proofs that use the whole-share rule require
`CEffAlg.NoAcquire1` when the rule is enabled. In the new standard
algebra that condition is false, so the corresponding results exclude
the rule. The effects on runs use `CEffRegR.acquire1` instead.
Silmaril’s [unconditional induction on standard derivations](standard-semorder.md)
uses the earlier constructors and algebra. The statements apply to
different derivation types.

## Refinement §4.15

All nine rows have public results. Row 5 still has a name condition
in Krishnaswami’s forward implication.

| Row | What is proved on runs |
| --- | --- |
| 1 · Sequencing and nodes | [Right sequencing and node congruence](run-cong-bind.md), even with live children. |
| 2 · Iteration | [Krishnaswami’s five clauses](krishnaswami-loop-runs.md) include both infinite tests. Silmaril’s `dagger_of_body_runs` omits growth of the invariant. |
| 3 · Frame | [Author proof and compatibility](frame-8126df13.md), including both directions of equivalence. |
| 4 · Equality interface | [`EqSemRuns.pool`](run-cong-interface.md) supplies the infinite loop premise of the earlier interface. |
| 5 · Uniformity | [Typed feedback](krishnaswami-fix-unif-runs.md) requires `KeepsNames` in the forward direction. A fitting start is internal to the proof. [Derived squares](ranked-derivations.md) on the earlier standard table need no name guard. |
| 6 · Holes | [Substitution](krishnaswami-closed-contexts.md) compares run-valid fillings in programs typed on runs. |
| 7 · Closed outcomes | [Scheduler comparison](krishnaswami-closed-runs.md) includes possible joint deadlock. |
| 8 · Base equations and choice | [Base-tree bridge](krishnaswami-law-runs.md) and [Silmaril’s characterization of choice](run-cong-choice.md) at the declared post. |
| 9 · Thread laws | [Krishnaswami’s fork laws](krishnaswami-fork-scheduling.md) and [independent tree laws](run-cong-thread-laws.md). Fork-first and fork-past retain local totality. The revised table omits unconditional exchange of two acquisitions. |

### Which name can the observer learn?

A semantic square relates a round to a round over a smaller state.
A child can keep a forgotten name after feedback. On the standard
heap the outstanding observation is **one execution with infinitely
many marked observer moves**. Matching each finite prefix does not
supply that execution.

| Step | Krishnaswami’s Lean result | Independent comparison |
| --- | --- | --- |
| Token separation | [Symmetric T0 and (F⁺)](../krishnaswami-pool-sides.md). At `289d585a`, `SidesOne.reach` permits selected returns under the initial-id test below. | [Trace the creators](round-sides.md) of fresh entries. In a valid round the selected side keeps out keys created by the other side. In an arbitrary pool, check the postcondition when the observer receives a fresh inside child’s result and run token. |
| D4 | [Restrict a divergent or infinitely marked run](../krishnaswami-rename-run.md) to the initial names and any infinite supply. At a known pool state the proof uses W1 and equivariance of the machine and formulas. | This permits a sequence of finite renamings agreeing on the names already known. A single finite permutation need not suffice. |
| (N), (E1) and T1 | `reach_supports_made` preserves a support avoiding secrets. `EquivRet.round_swap` compares projected rounds. `Script.replay` records a history before quantifying over the permitted sets of histories at `e305ed93`. | [Exact histories](pool-scripts.md), [realizable named streams](named-run-scripts.md) and [the one-fresh-name criterion](observer-world.md). Moving the observer alone can fail. The shared table must move too. |
| (E2) | `LeR.given_apart` and `EquivRet.round_given_apart` require an initial support avoiding the secrets on the target side, including the table. An observer label may mention a secret only if the pool gives it. The compared move must fit and its new names must be fresh. | [Literal exclusion fails](../../guides/ssa-round-disclosure.md) when a lock already caches a forgotten name. [Removing cached copies](../../guides/ssa-payload-swap.md) is conditional on the formulas and available permissions. |

**Returns in the two separation theorems.** From an initial
invariant, `SidesOne.reach` takes (F), (F⁺) and W1. At **every
reachable state**, every thread at a return leaf must have its id
in the original reservation `D₀`. Initially known selected
threads may return. Fresh children on **either** side may not.
The symmetric `Sides.reach` also excludes selected returns and
needs no (F⁺). For one-way exclusion, bound lock formulas and
thread formulas separately even when they have the same key.

**Supports in the script argument.** (N) and (E2) use W1,
no invention and persistence of actions. (N) starts from a
sound pool. Both use the observer-label condition in the E2
row. (E1) needs the commuting square, an invariant stable
under renaming outside the parameters and a supported map.
The permutation fixes the parameters, the image’s support
and the part’s support. Both inputs fit the reservation.
For T1 each move must include its fresh names among the names
made known, and the permitted histories must contain every
prefix of the recorded history.

The conditional E2 theorem does not clear old caches or prevent all
later deposits. A proof by scripts still needs compatible stand-ins
for secrets through changes of access, followed by a single infinite
replay. Silmaril’s [same-image divergence proof](same-image.md) and
[conditional feedback simulations](loop-loss-descent.md) avoid some
of these steps. The [generic refutation](history-uniformity.md)
uses a different resource model.

## When can a total witness depend on the input?

In `total-runs.md` §10, at fixed environment and argument:

| Interpretation | What the witness must do |
| --- | --- |
| Threadwise totality | The program itself satisfies the total rules, including the decreasing level tests. [X4](krishnaswami-pool-levels.md) separates this property from equality on runs. |
| Pointwise lower closure (T↓) | `Ref.scTotBelow` requires validity at the starting reservation and a threadwise total upper tree for this holding. Its reservation may be larger. `SC.Pool.TotBelow` alone supplies the upper bound, without the separate initial validity clause. |
| Uniform upper tree | Choose one tree for all admitted holdings. The [whole and half shares](coherent-union.md), [equal ceilings](equal-ceiling-union.md) and [identical tokens](same-token-union.md) give three distinct obstructions. |
| Hereditary closure (T⇓) | `SC.Pool.TotCl` requires validity and either one unfolding of the total relation or replacement of a prefix by an upper bound with the continuation retained. The recursive premises have smaller ordinal stages. At the judgement level `Ref.scTotCl` tests each ceiling and lockset allowed by the token. |

**Established in the source.** From `18441d55`, present totality
implies T↓, which implies T⇓, which implies validity on runs at
the judgement level. Both relations are lower sets under W1. At
`60339516`, `TotCl.bind` and `.dagger` prove composition **at a part**.
They use W1, persistence, equivariance of the machine and formulas,
no invention and support of the continuation or loop body. Iteration
requires a growing final post and a decrease in any well-founded
relation. The next index need not be a function of the return.

**Read-only invariance (O2).** `Ref.scTotBelow_roInv` needs W1,
a fitting start for each input and lockset-insensitive **exits**.
Under these conditions the witness can be a return chosen at the
input. `Ref.scTotCl_roInv_of_ends` additionally requires the
return bound. This excludes the bottom alternative in the read-only
effect. Neither theorem adds a total rule. Silmaril proves
[a heap variant with compatible held levels](uniform-total.md)
and a counterexample without the required restrictions.

**Where the manuscript goes further.** X5(c) proposes a pointwise
failure at acquisition and sequencing for a lock formula admitting
two kinds of payload. The standard formula grammar lacks that
disjunction. The missing argument excludes *every* possible upper
tree, including trees with children. The uniform examples above
do not settle pointwise failure. Conversely, determining the next
variant from the current one and the reply does not choose a single
witness when the **initial** variant is hidden. See the
[one-round counterexample](same-token-union.md) and a
[sufficient cover condition](total-variant-loop.md).

**An end theorem for T⇓ is still needed.** Section 10.4 proposes
induction on the multiset of thread stages. A proof must preserve
pool soundness after replacing a thread, handle larger reservations,
exclude circular waits and transfer the result to the scheduler.
The absence of divergence at reachable observer states would also
settle the bottom case in O2. The full rule induction with T⇓ and
native RA termination and deadlock exclusion under the new readings
are separate obligations at this pin.

## Revisions and public coverage

The comparison starts at the [name release][switch]. The frozen
`60339516` trees are `1728a550e37e36fd5e7feb9d897504c8a4667274`
for Lean and `c91adf99e8c41933dd839cccc741b940ea93a635` for the
manuscript. The delta adds 12 Lean modules, edits 67 and changes
11 notes. The [base §1.9 record questions][base] are unchanged.

The table counts changed Lean files at each step, including
umbrellas. The notes-only commits between these steps are
`cbfc68da` (links), `636b927f` (decision 73 and §10)
and `be819797` (links). Public coverage here uses
[`772fd26f84`](https://github.com/hiloopai/silmaril-lean/commit/772fd26f84882950cfafd2a1bc8488ac7988db3f).
Entries marked **source** have no matching versioned release
at that public revision. Later ports are in the [ledger][current].

| Source revision | Lean files | Coverage at this public revision |
| --- | ---: | --- |
| `efc4d371f26243b144b542219110dfae3b6fc4c4` | 3 | [Symmetric T0 and (F⁺)](../krishnaswami-pool-sides.md) |
| `4a624ed5280b4ac5e75b33e45f8e074778a19d78` | 4 | [D4](../krishnaswami-rename-run.md) |
| `ff77e9047eafd3ef8dc127ac841d28152639861d` | 49 | Source · acquisition effect and segment hypotheses |
| `289d585a765bc1737371ed5ef57352dee26cf747` | 5 | Source · one-way separation, (N), (E1) and scripts |
| `e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f` | 3 | Source · conditional E2 and revised replay |
| `ddf4dcc1116f105276491c273e51aef94a960449` | 21 | Source · partial invariance and soundness |
| `18441d559317ae12b4923737e10daf7ca64b1f30` | 3 | Source · T↓ and T⇓ |
| `60339516e2b6f1faa0aac140207081adfca4c53e` | 3 | Source · O2 and hereditary sequencing and iteration |

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[current]: ../current.md
[switch]: ../krishnaswami-switch.md
[base]: ../current.md#remaining-proof-questions
