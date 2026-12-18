# Neel Krishnaswami’s SSA formalization

**Neel Krishnaswami** wrote the upstream Lean development, proofs and explanatory
text in *ssa-v2*. This adaptation is published with his permission.

## Default import

Use [`Silmaril.SSA.KrishnaswamiCurrent.Thms`](../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean)
for the current collection. The
[edition through `f590ad4c`](../../docs/ssa/ssa-v2/krishnaswami-f590ad4c.md)
includes Krishnaswami's successive lazy observers and forward simulations,
including the split state relation, guarded step and continuation proofs
and conditional stage theorem. It preserves the earlier editions.
Silmaril supplies the cumulative imports, comparisons between versions,
clients and checks. The [independent StageLink proofs](../../docs/ssa/ssa-v2/comparisons/stage-link.md)
have a separate import.

In the
[edition through `4e6bef02`](../../docs/ssa/ssa-v2/krishnaswami-4e6bef02.md)
Krishnaswami proves partial equivariance for a known name, the
receipt and probe-chain theorems, and the continuation case of
forward simulation. The guide distinguishes the successive
hypotheses. Silmaril uses his chain theorem to find a pool step
changing an observer-side entry before a name is given.

The [edition through `eacde6ef`](../../docs/ssa/ssa-v2/krishnaswami-eacde6ef.md)
includes Krishnaswami’s three versions of the forward relation,
his entry, tight-observer and finite backward proofs, and his
conditional prefix and guarded merge results. It includes his
refutation of the first partial equivariance claim and his conditional
receipt theorem. Silmaril’s client
combines his merge, marked systems and orbit proof to derive
divergence at a specified state under explicit hypotheses.
The guide distinguishes the independent Silmaril proofs.

At `710257e1` Krishnaswami proves the
[backward simulation with pool steps counted](../../docs/ssa/ssa-v2/krishnaswami-710257e1.md).
Silmaril derives the marked-move conclusion for a source that can
keep taking pool steps under the conditions in that guide.

At `dd41cec8` and `6807f849`
Krishnaswami proves the [entry and pool-step results](../../docs/ssa/ssa-v2/krishnaswami-6807f849.md).
Silmaril contributes the invariant comparison and the example
transferring autonomous divergence between related states. Silmaril
also [formalizes Krishnaswami’s counterexample](../../docs/ssa/ssa-v2/liberal-join-counterexample.md)
to matching unrestricted observer moves.

Krishnaswami proves the [guarded
backward simulation and conditional entry result](../../docs/ssa/ssa-v2/krishnaswami-2e3b0cdc.md)
at `292a0645` and `2e3b0cdc`. Silmaril supplies the comparison
of the two observers and the client using the earlier target relation.

The [earlier observer editions](../../docs/ssa/ssa-v2/krishnaswami-4648594c.md)
cover Krishnaswami’s results on false-flag uniformity and the
backward simulation through Lean revision `4648594c` and
manuscript revision `306d3868`, with an addendum at `acc83fbe`. Silmaril contributes the
cumulative imports, comparison tools and paired scheduler clients.

The [edition through `1eb1e67f`](../../docs/ssa/ssa-v2/krishnaswami-1eb1e67f.md)
identifies Krishnaswami's source revisions, their Lean and manuscript trees,
the rule tables and Silmaril's declaration checks.

## Historical protocols import

Use [`Silmaril.SSA.KrishnaswamiProtocols.Thms`](../../Silmaril/SSA/KrishnaswamiProtocols/Thms.lean)
for revision `1e57f9a6d08ccf249e943f48566cb0243248574f`. Its Git trees
are `821785e04716d86cf02a6ec233e5cd948d5efe7a` for `lean/` and
`3e5ccb31adcdafe22a0b302b8a5941b300a4058c` for `notes/`.
See the [public imports](../../docs/ssa/ssa-v2/krishnaswami-protocols.md)
and the [comparison with bed92cca](../../docs/ssa/ssa-v2/comparisons/protocols-1e57f9a6.md)
for the revised allocation rule, model morphisms and proofs about returning runs.
The [SSA index](../../docs/ssa/README.md) links the earlier imports.

## Joint import through 2cf150ea

Krishnaswami defines the two lower closures of total safety and
proves the closed hereditary scheduler theorem in *ssa-v2* at
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. The [joint import and
declaration comparison](../../docs/ssa/ssa-v2/krishnaswami-2cf150ea.md)
identify the historical versions and the translation of source names.
Silmaril supplies the joint header, two adapters using his proofs,
the typed clients and the comparison tools.

## Judgements on runs

In decision 72 of *ssa-v2*, Krishnaswami makes runs the default
interpretation of SC judgements. The
[versioned names at `945d621412185caf8742b5dff0f7ac512a6180b3`](../../docs/ssa/ssa-v2/krishnaswami-switch.md)
refer to his earlier predicates and proofs. Silmaril supplies the
namespace, name map, compatibility checks and client.

Krishnaswami also proves [separation of token keys and the symmetric
pool invariant](../../docs/ssa/ssa-v2/krishnaswami-pool-sides.md)
at `efc4d371` and [renaming for infinite runs](../../docs/ssa/ssa-v2/krishnaswami-rename-run.md)
at `4a624ed5`. The guides give the full revisions and public imports.

## Selectable equality premises

Neel Krishnaswami introduced the selectable equality premise for region
and label effect transfer at `a743ddf418004dd17b504a146be59e99a84b64d5`.
He revised the closed SC and RA results at
`48b69ab84aa82be441c36f6c24e1a5456d05460a`. The
[effect-transfer guide](../../docs/ssa/ssa-v2/krishnaswami-eq-effect.md)
identifies his source files, rules and proofs and the Silmaril clients
and compiler checks.

## Equality of SC thread trees on valid runs

At `19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f` of *ssa-v2*,
Krishnaswami gives the finite loop rules and a pool equality instance
conditional on the two infinite loop observations. At
`5681a2c5c2862dfde90b9e54086289850220bc8f` he proves these
observations and supplies the instance without a loop premise. The
[comparison](../../docs/ssa/ssa-v2/comparisons/run-cong-interface.md)
records the source blobs and distinguishes his proofs from
Silmaril’s typing bridges and client.

Krishnaswami also proves the SC laws for inlining a child, running
a local child first and delaying a fork across a local parent prefix.
The [fork scheduling guide](../../docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md)
identifies the ten files under `lean/SSA/SC/Thread/` at
`e04d168ec2635047a28e811ac3a9ae083c458cab`, the revised simulations
and the independent Silmaril laws and client.

## Effects on SC runs

Neel Krishnaswami introduced `EffR`, `EffREnd` and `EffRSeq` under
`lean/SSA/SC/Thread/` at `9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`.
The Git trees are `2967348b2998ed093ff513043ed068b5a5794bc5` for
`lean/` and `2db13314a5d35eb0939d543e5f3441556d3be44b` for `notes/`.
The [§7.10 comparison](../../docs/ssa/ssa-v2/comparisons/fitting-effect-starts.md)
identifies the shared imports and distinguishes Silmaril's fitting-start
criterion, heap counterexample and indexed read-only rule.

The [SC effect guide](../../docs/ssa/ssa-v2/krishnaswami-run-effects.md)
indexes Neel Krishnaswami’s eight effect modules at
`8534662a670c931932688fa01a0e2080c3c3ea1b`. The Git trees are
`e2f9baa90b9ce8ebb9ccbc5750efceea175dee02` for `lean/` and
`b510a33a7292d7c911201232dda04f4e37b17ee9` for `notes/`.
Silmaril supplies the comparison with its earlier implementation
of §7, the heap-lock threshold and the clients. It also formalizes
Krishnaswami’s example in §7.10 (L10) at
`3568018a128efd93f37f645baf815da429f49370` (same Lean tree,
notes tree `e5752e55c3eb8ba13ca14422215f6f352242f59f`).

The same import includes his ninth module, `lean/SSA/SC/Thread/EffRBind.lean`,
at `94785256fc1e5de0db30162f6e0627b0279c56d8`. The Git trees are
`44ff47e46ec93c3f8650e7c0e628cbe461801766` for `lean/` and
`b0ba5e05d47ac7fef2efc116e3ae2e28e752965f` for `notes/`.
Silmaril supplies the principal stop rule and partial stoup substitution
for input effects satisfying `det → ro`.

At `4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`, **Neel Krishnaswami**
defines the inductive predicate (F) of §7.13 and proves its thread rules.
The [Thread guide](../../docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md)
indexes his five revised files under `lean/SSA/SC/Thread/` and distinguishes
Silmaril’s equivalence proofs and client. The Git trees are
`9ec5e0eb2bbd73f44660075b3796e4f8affebc80` for `lean/` and
`4929b92de908576a5419ea4ecb0ffd63c9989cf5` for `notes/`.
The [joint release](../../docs/ssa/ssa-v2/krishnaswami-det-runs.md)
includes Krishnaswami’s downstream SC and RA soundness proofs and
the law premises that use his revised effects. Silmaril supplies the
comparison with historical judgments and the loop client.

At `990f4482dfe327f5a27021e26ae4f34469b577f9`, Krishnaswami states
the converse (C) of §7.13 as `Pool.DetConv` in
`lean/SSA/SC/Thread/EffRConv.lean`. The [converse guide](../../docs/ssa/ssa-v2/krishnaswami-det-conv.md)
distinguishes his definition from Silmaril’s proof on the standard heap.
The [choice rule](../../docs/ssa/ssa-v2/krishnaswami-det-order.md)
indexes his generic and standard `DetOrder` theorems at this revision.
The [standard soundness supplement](../../docs/ssa/ssa-v2/krishnaswami-sound-order-converse.md)
credits his two theorems in section `Conv` of `lean/SSA/SC/Std/SoundRunsOrderLaws.lean`.
The Git trees are `6f3bb770daa9763c29d761b19701a7cebc10ff17` for
`lean/` and `4adfbba777e2c874d6894b3e183aeba18b76940d` for `notes/`.

Krishnaswami derives the heap equation under `CRule.NoDetRo` at
`159258dd064e7c4fbffc2023d795a84327b6c3e7` and shares the deadlock,
fork and observation proofs at `014e1d3abdbd796da37553646f2c993516745ff8`.
The [rule permissions guide](../../docs/ssa/ssa-v2/krishnaswami-shared-runs.md)
identifies the earlier owners, new derivations and Silmaril’s (P5)
corollary. The latter revision has Git trees
`2c048fe3e3a7dbfa46f48177d21b4e43cc41d1a8` for `lean/` and
`a5ac8e25c583d8a5f6cdf03cbd1cb7cc0982e981` for `notes/`.

At `54a6cc9d1e617a33fcd017ce324b6fc3eac4483d`, **Neel Krishnaswami**
defines `DetThru` and proves the base-tree, order, converse and choice
results of §7.14. The [replay guide](../../docs/ssa/ssa-v2/krishnaswami-det-thru.md)
indexes his four files under `lean/SSA/SC/Thread/` and separates his
proofs from the independent Silmaril development and clients.

At `b0560279ae0041ad8f793478473b08c933f2d774`, **Neel Krishnaswami**
proves revised sequencing, iteration, the inductive replay theorem and
the deterministic converse under locality. The [release guide](../../docs/ssa/ssa-v2/krishnaswami-det-thru-all.md)
identifies his five thread modules and standard heap soundness module
under `lean/SSA/SC/`, and compares them with Silmaril's independent proofs.

## Total triples on runs

At `2a6dc9b04c26ee5d743c6330178da0673a4bf605`, **Neel Krishnaswami**
proves closed totality below a witness and finiteness of internal work
on each run. The [SC guide](../../docs/ssa/ssa-v2/krishnaswami-total-runs.md)
indexes the five new modules and distinguishes them from Silmaril's
independent theorems and client. The Git trees are
`f189e6361bb3357d7e0f69e3785e448b591d71d6` for `lean/` and
`a6bf01a2ff7ade2a9371f1425b30beff02c89a71` for `notes/`.

At `63e9a0d7f722db5903860cc7a6fef1b6679a1658`, Krishnaswami
proves soundness in the partial RA relation on erased SC runs.
The [RA guide](../../docs/ssa/ssa-v2/krishnaswami-ra-erased-runs.md)
indexes `lean/SSA/RA/SafetyRunsErase.lean`. The Git trees are
`f2f94bd295d834ffe5219031088d6866490daa55` for `lean/` and
`0f2c1ec239ad0ab1a80d76dc8425fa73dbeb6e5f` for `notes/`.
At `d92c7ea60350d4e818fe68f39d23bc43f1a14b41` he proposes
three native end theorems in `total-runs.md` §5.2. Silmaril
supplies the comparison and the clients using its independent
closed scheduler proofs.

At `ccc6d3b1faa9648dbc227b94780c371d2d76cc27`, **Neel Krishnaswami**
proves the native RA scheduler theorems from validity on runs.
The [closed RA guide](../../docs/ssa/ssa-v2/krishnaswami-ra-end-runs.md)
and [manifest](../../docs/ssa/ssa-v2/delta-ra-end-runs.tsv) identify
his invariant, step simulation, exit and adequacy proofs.
The Git trees are `7c636dd34babce1e6022a6b21e57425b943d95f6` for
`lean/` and `133765e72bc84fde2b97951b9ee97e6d2de2d4de` for `notes/`.
Silmaril supplies the versioned headers, comparison and heap client.

## CAS lock and counter

The [comparison at `23870e57b5cdd0dd9ca090d0188d955921877f3e`](../../docs/ssa/ssa-v2/comparisons/cas-use-23870e57.md)
distinguishes Krishnaswami’s resource proofs from Silmaril’s additional
proofs about retrying a CAS. This revision has Git trees
`15c6e1290f485ef84b757ab424ad0b77302b1b0a` for `lean/` and
`7cf196c37679d4e3b32e710cf8ada8ab532354f0` for `notes/`.

## Message passing and pool refinement

At `a2ebf544f396e3308a97fe978015623e04822480`, Krishnaswami proves
the atomic message program and proposes new observations and safety
conditions for pools. The [comparison](../../docs/ssa/ssa-v2/comparisons/refinement-a2ebf544.md)
separates his proofs and proposals from Silmaril's independent results.
The Git trees are `5ddba1f8f5d16ee89735dae92fca13df364cf225` for
`lean/` and `de93dcd0dd526b963280bcb4705b66de868f44db` for `notes/`.

## Partial triples and deadlock

At `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`, Krishnaswami
proves the local fault and stuck-pool results and develops the
atomic relabelling and counter. The [decision 67 comparison](../../docs/ssa/ssa-v2/comparisons/refinement-e62cbca4.md)
identifies his results and Silmaril's independent tests.
The Git trees are `6cfcc5f1568ca74968d48025a48e051115ff4b04`
for `lean/` and `6210aceb35ecb174903efe93e8195f5bc4e43b6a` for `notes/`.

## Lock levels and equality on SC runs

**Neel Krishnaswami** wrote `lean/SSA/SC/Thread/PoolTotLevels.lean`
in *ssa-v2* at `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
The Git trees are `9a64cc33849163d464f71b0592f054e428125813`
for `lean/` and `52cc0fddef2f5288a65551e182b2fa1b71490ad8` for `notes/`.
The [X4 guide](../../docs/ssa/ssa-v2/comparisons/krishnaswami-pool-levels.md)
indexes his proofs for the four operations in `notes/concurrent/total-runs.md`
§3.3 and distinguishes Silmaril’s clients on strict decrease and the standard heap.

## Erasure on the standard RA machine

In *ssa-v2* at `b386361f1474bef0a1fa8e1767dde391a16f02b7`,
Neel Krishnaswami proves partial and total triples for erased programs on
the standard release/acquire machine without ghost steps. The Git trees
are `0ed937bc61cfd7c8980bd703327f07ff17863439` for `lean/` and
`d46176aeaf48237a15e46d14b5746f1810ada482` for `notes/`.
The [version guide](../../docs/ssa/ssa-v2/krishnaswami-relabel-sound.md)
distinguishes his general comparison and typed results from Silmaril’s
compatibility equations, exports and client.

## Sequencing on valid runs

Neel Krishnaswami proves row 1 of *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, at
`952b94c28e596adacb74fd2256af33d816556940`.
The Git trees are `eda557a566eec93a8d2698f1cdb5fd3a3962fce3` for
`lean/` and `f45ca138465744b35ab119f9ebc7141e52803dfd` for `notes/`.
The [guide](../../docs/ssa/ssa-v2/comparisons/run-cong-bind.md)
identifies his proofs and Silmaril’s import, name exports and worked example.

## Feedback labels on valid runs

**Neel Krishnaswami** wrote `PoolValidStart`, `EqUnifRuns` and
`PoolUnifEqRuns` in *ssa-v2* at
`952a19cc2f180390b1094bccffd6788e76e9a6da`. The Git trees are
`ee813ceb951146b3df42f84ade91646d7d1f13fd` for `lean/` and
`4aa9d6267dddb271d45ce530157c0752b369eccc` for `notes/`.
The [guide](../../docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md)
covers his name-preserving label rule from §4.15 of
`notes/concurrent/refinement.md` and Silmaril’s direct pool client.

At `49fd2e6a887431e970d0ac7d1bf321a7ff42da72`, Krishnaswami makes
`SSA.Ref.supports_dagger_of` public in `EqUnifRuns`. The
[update](../../docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md#support-of-a-loop)
records the two revised source files. The Git trees are
`35b3c77e5dc921030de8b38a919f1d8f0723614d` for `lean/` and
`422b9d1b6d09d8b8eb7d94fb6b324d3bf8961302` for `notes/`.

## SC scripts and one-way token exclusion

**Neel Krishnaswami** wrote the *ssa-v2* definitions and proofs in
`lean/SSA/SC/Thread/{PoolNamesMade,PoolScript,PoolSidesOne,PoolUnifSwap}.lean`
at `289d585a765bc1737371ed5ef57352dee26cf747` and
`lean/SSA/SC/Thread/PoolUnifSecret.lean` and the revised script replay
at `e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f`.
The [manifest](../../docs/ssa/ssa-v2/delta-pool-script.tsv) covers both
revisions, including the imports in `lean/SSA/SC.lean`.
The [guide](../../docs/ssa/ssa-v2/krishnaswami-pool-script.md) distinguishes
his proofs from the independent Silmaril results about recorded paths.

## Token support and heap renaming

**Neel Krishnaswami** wrote the definitions and proofs in
`lean/SSA/SC/Thread/PoolTokNamed.lean` and `lean/SSA/SC/Std/TokNamed.lean`
in *ssa-v2* at `cd7d3314710bc0bb2a140bbb4a6c12b79718d731`.
The Git trees are `a78f4c0ee3d5accdd93d6d7d599a0c3f19bacc8a` for `lean/`
and `e06ca2687eb5f1aee50d850de96ef7bc9739a46d` for `notes/`.
The [file table](../../docs/ssa/ssa-v2/delta-tok-named.tsv) includes
both new imports in `lean/SSA/SC.lean`. The [comparison](../../docs/ssa/ssa-v2/krishnaswami-tok-named.md)
covers (F) and (V) in `notes/concurrent/refinement.md` §4.15
and Silmaril’s application to lock repair.

## Loop uniformity on valid runs

Neel Krishnaswami proves the SC pool rules of *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, row 5, at
`e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
The Git trees are `f30ffd8b76f05b34ab8eb94345f0ae6f1ca0a3d7` for
`lean/` and `a529062cc91b051bb96b30e7056c28d32a00b2b9` for `notes/`.
The [guide](../../docs/ssa/ssa-v2/comparisons/krishnaswami-unif-runs.md)
identifies his two source modules, the versioned names and Silmaril’s client.

## Original import

The original source revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`, with Git tree
`5f1180ec3dd48029f7b7350435f90ed3260acfcc` for `lean/`.

Import `Silmaril.SSA.Krishnaswami.Thms` for that version. Its
declaration namespace is `SSA`. For `lean/SSA/X/Y.lean`, the public import is
`Silmaril.SSA.Krishnaswami.X.Y.Thms`.
The [original guide](../../docs/ssa/guides/ssa-krishnaswami.md) identifies the public
results, their assumptions, Silmaril's changes and further references.

## Abstract SC equality rules on runs

At `dd6c851bb38845ae472ca052188a7c475d60ca92`, Krishnaswami derives
the typed equality rules from the abstract run interface. The
[guide](../../docs/ssa/ssa-v2/comparisons/eqsem-runs-rules.md)
identifies his proofs, the source blob and Silmaril’s two bridges.

## Other versions and attribution

| Revision | Guides |
| --- | --- |
| `dc29232` | [Proofs for the original calculus](../../docs/ssa/guides/ssa-krishnaswami-extensions.md) and [revised calculus](../../docs/ssa/guides/ssa-krishnaswami-revised.md) |
| `418a92e` | [Release/acquire histories, scheduler and total laws](../../docs/ssa/guides/ssa-krishnaswami-dec16.md) |
| `b387723` | [Thread and lock laws](../../docs/ssa/guides/ssa-krishnaswami-b387.md) |
| `9ba67f0` | [Marked terms, safety and erasure](../../docs/ssa/guides/ssa-krishnaswami-9ba.md) |
| `97309f8` | [Marked calculus and descriptive names](../../docs/ssa/guides/ssa-krishnaswami-marked.md) and [separation-logic comparison](../../docs/ssa/ssa-v2/comparisons/revisions-dec16.md) |
| `59941fd` | [Atomic fault freedom and erased equations](../../docs/ssa/guides/ssa-krishnaswami-599.md), with the same Lean sources as `d0f1526` |
| `d0f15269497719d2a8091ced09a7ffb75c61d348` | [Named atomic safety and erasure results](../../docs/ssa/guides/ssa-krishnaswami-atomic.md). Git tree of `lean/` is `1ba8b370686382b0b6b6dd7f6d757c5d9137a9db`. |
| `bed92cca65c5cd18f093585f182c6932944f0ddc` | [CAS rules and the erased-program interpretation](../../docs/ssa/ssa-v2/krishnaswami-cas.md). Git tree of `lean/` is `798557a305b8138503670f087c194d870403b53a`. |

Silmaril contributors adapted the imports, names and proof layout for
Silmaril's Lean and Mathlib versions. The
[bridges](../../docs/ssa/guides/ssa-krishnaswami-bridge.md) and
[corrections](../../docs/ssa/ssa-v2/corrections.md)
distinguish independent results from Krishnaswami's proofs.

The original pinned repository contains no license file. We do not infer a
separate upstream license or claim authorship of the original work. Citations
refer to the accompanying `notes/` and their
[references](../../docs/ssa/ssa-v2/papers.md).
Third-party works retain their own attribution and terms. No paper files are included.
