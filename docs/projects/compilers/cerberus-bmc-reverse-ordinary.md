# Reverse interpretation of the installed ordinary RC11 fragment

`Admission.OrdinaryVerdicts.Reverse` checks an extension in the opposite
direction from `local_ordinary_of_check`. The input to `build` is the
independent source candidate, the Event equivalence, and that candidate's RF
inverse. It has no queue, admission table, model, or readout input. It gives the
installed CAT symbols interpretations from actual source named bindings and
source primitives. In particular the `sb_rf` clocks count predecessors in the
positive closure of the *source* `sb | rf` matrix. `rank_of_build` proves
strict increase on its live edges given source acyclicity: for an edge `a→b`,
all predecessors of `a` are predecessors of `b`, and `a` belongs only to the
latter set. The builder requires empty active SC and fence classifications.
`psc_of_build` proves the source's guarded PSC empty; the scoped interpretation
sets all installed PSC helper cells to false and gives the unused SC clock a
total value. These are new choices, not the forward receipt's values.

`indexed` separately checks the actual rooted CAT shapes and complete unique
coverage in the enumerator's installed memory index. `proveTemplates` folds
the matched typed expression trees, including their actual DAG references,
under this source algebra. It needs no solver invocation, status, secondary
model, model completion or sidecar readouts. `holds_of_checks` transfers the
composed values to the actual term references via `evalMatchedWith`;
`extension_of_checks` packages the resulting source-driven interpretation.
The checked finite cut comprises all 90 verdict roots and 108 PSC equations.
`extension_of_checks` requires that separate finite computation. The stronger
`templates_of_source` discharges it from `OrdinaryChecks`, a successful
source build, active RF-selector agreement, and syntactic coverage and leaf
shapes. The build enforces the empty active SC/fence cut and interprets the
classifier as Load or Store, never RMW. `holds_of_source` then attaches this
result to the installed queue using the separately checked AST/index match.
No root truth is a premise of the stronger theorem. The algebra rejects
wrong result sorts for Boolean operators, constants, and strict comparisons;
constructors must belong to Event or EventType as appropriate. Equality also
rejects mixed argument sorts. The typed matcher separately checks the full
DAG signatures and pins the intended operator names and Event endpoints.

Regression: the pinned candidate's extension satisfies the 198 templates.
Changing its supplied RF inverse for Event 2 from Event 1 to future Event 3
leaves the source rank in place but breaks the installed `sb | rf` operand
bridge and is rejected. The check does not substitute an observed selector or
clock when matching fails.

## Boundary

`CatSmt.script_sat_iff`, `CatSmt.Staged.extend_binding`/`extend_check`,
`GuardedSmt.eval_iff_transGen`, and `WitnessSmt.script_sat_iff` justify the
library's *own* guarded SMT encodings. They do not identify their equations
with GenericModel's installed queue. In particular GenericModel uses integer
order implications for acyclicity rather than the staged library's closure
diagonal. This reverse checker establishes the attached fragment via typed
syntax and the source algebra instead.

The fragment does **not** include Common guard, type, memory-order, scalar
RF/value, location, allocation, or coherence-clock constraints (even where the
interpretation gives some of those symbols a value). It does not check the
SSA/binding/assume/return/blocker batches. It assigns named values to
`hb`/`sb`/`eco`/`fr`/`mo` for use in verdicts but does not assert satisfaction
of their defining families here. In particular `scb`, `fhb` and `hbf` are
leaves of the matched `psc_base` trees: their **own installed definitions**
are outside the checked roots, as are `sb_neq_loc`, release-sequence/`rfstar`,
synchronizes-with, and the separate builtin HB export. No `race` or other
flag/UB judgement, full SMT model extension, or capture authenticity follows.

The first unproved installed definitions after the ordinary verdict roots
are `race` and `conflict` (GenericModel slots 414–485); a defining equation
for `race` is distinct from an ordinary admission check or a UB verdict.
The release-sequence bindings `rs`, `rs_prime`, `rfstar` (954–1061) were
first identified from reverse binding order and 36-row grids, then captured
and proved separately below. Even for the
HB/ECO operand definitions captured in the forward direction, the ordinary
reverse theorem does not assert satisfaction of their own equations.

## Captured PSC dependency grids

The `--psc-dependencies` slice captures function 484's CAT and enumerator
indices together, with no value sidecar. Both families contain 36 typed roots:

| Family | GenericModel slots | Memory slots | Pre-block solver ordinals |
| --- | --- | --- | --- |
| `scb` | 594–629 | 596–631 | 772–807 |
| `sb_neq_loc` | 630–665 | 632–667 | 808–843 |

`PscDependencies.indexed` checks the full two grids and their attached typed
syntax. `sb_other_loc_of_build` discharges the `sb_neq_loc` family under the
source-built interpretation, with no root truth premise: it uses the actual
source binding equation and the same reindexed `sb`, ordered location, and
endpoint activity operands. Swapping a different Event pair's equation into
an otherwise unchanged indexed slot is rejected.

`scb_of_build` separately discharges the 36 `scb` roots (previously only
captured and shape-checked). Its trees use `sb | sb_neq_loc ; hb ; sb_neq_loc
| (hb & loc) | mo | fr`. The proof reindexes both guarded pivot sums through
the source Event equivalence and uses the exact `hb`/`mo`/`fr` directions.
`same_loc!154` is interpreted as the source witness's ordered `loc` cell,
not as a comparison of free addresses. The test changes one inner pivot's
guard to a different Event while preserving table validity and queue indices;
the typed tree checker rejects it.

The own definitions of the HB/MO/FR operands are not discharged by this
proof. No `race`, `conflict`, or UB equations were added to this slice.

Apply `tools/cerberus-bmc/psc-dependencies-v1.patch` on top of the ordinary
verdict observer patches and rebuild the pinned executable. Replay with
`tools/cerberus-bmc/capture-typed-profile.sh --psc-dependencies PATCHED_CHECKOUT NEW_OUTPUT_DIRECTORY`.
The CAT and enumerator SHA-256 values are
`0fd5c62ffc47b796392c6c334cd537180663fe5c5454dcc394c6cd6124a8ee34` and
`787d5e0147572f907878df4712e047fb60249b2e730877f0b89b8b0398fc9233`.

## Separate fence-helper slice

`--psc-fence-dependencies` captures only these additional families, with the
CAT terms and queue index from the same function/checkpoint, not model values:

| Family | GenericModel slots | Memory slots | Pre-block solver ordinals |
| --- | --- | --- | --- |
| `hbf` | 666–701 | 668–703 | 844–879 |
| `fhb` | 702–737 | 704–739 | 880–915 |

`PscFenceDependencies.indexed` pins all 72 equations to their exact Event
pair, relation symbol and literal `false` RHS. `holds_of_build` proves their
indexed evaluation: source `hbf = hb? ; [F & SC]` is empty at the **target**
and `fhb = [F & SC] ; hb?` at the **source**, by the active-event cut already
checked by `build`. Inactive endpoints are handled explicitly. No equation for
`hb` is needed to show either identity side empty. A typed exchange of the
left-hand symbol at the same Event pair stays queue-attached but fails the
shape check. Changing a live source Event to SC fails the build cut.

Apply `psc-fence-dependencies-v1.patch` after `psc-dependencies-v1.patch`,
rebuild, and replay with `capture-typed-profile.sh --psc-fence-dependencies`.
The CAT and enumerator SHA-256 values are
`5e8606c2eead3db06380591bbea821ba12c707a62e32e0b6204b982e923a19a1` and
`6875748fee5f456965a439ce163b599a80aa6272a93a335282617dceda10a325`.

## Reverse FR, using the existing verdict checkpoint

`Fr.indexed` reuses the 36 `fr!175` roots from the paired verdict CAT and
queue receipts: GenericModel 774–809, memory 776–811, and pre-block solver
ordinals 952–987. No capture changes are needed. The 12 read-source equations
have endpoint guards, a guard at every `rf⁻¹ ; mo` pivot, and explicit diagonal
exclusion. The other 24 equations have a literal false RHS. The checker pins
the actual RF-map and MO operand identities and checks the static read
partition against the source-built interpretation.

`Fr.holds_of_build` proves all 36 equations with no root-truth premise. The
checked selector supplies forward RF for active Events; the installed FR
sums use that map in reverse (`rf(pivot, read)`), and reindex the pivots by
Event identity. The source FR binding gates the non-reader complement. A
wrong RF-map pivot index is rejected even with unchanged installed equation
roots and queue indices, and a rebuilt source with a changed read
classification fails the partition check.

## Reverse MO and the clock boundary

The FR proof uses source MO cells; the separate `Mo.holds_of_build` theorem
now discharges all 36 `mo!176` roots from the existing verdict checkpoint:
GenericModel 810–845, memory 812–847, and pre-block solver ordinals 988–1023.
The indexed checker joins the exact ordered CO-map child for the 16
writer-pair equations and matches literal false for the 20 non-writer
complement equations. It uses the same static partition check as FR.

`Mo.checkOrdering` has no capture or root input. It checks the source
Load/Store cut and that the proposed clocks' strict order, writer classes and
ordered source `loc` give the raw source CO matrix. With that interpretation,
the source binding equation supplies the guards and writer complement; the
proof then evaluates the indexed installed equations. The source CO clock
interpretation is separate from `sb_rf` ranks and is absent unless supplied.

The regression exchanges the source clocks of Events 1 and 3. The altered
assignment retains the source zero/positive checks, but disagrees with
source CO and makes the exact installed `mo(1,3)` equality evaluate false.
The **Common** clock assertions are not consequences of MO ordering. The
separate `--common-co` capture covers the full contiguous Common window:

| Family | GenericModel slots | Memory slots | Pre-block solver ordinals |
| --- | --- | --- | --- |
| `well_formed_co` (`apart`) | 182–197 | 184–199 | 360–375 |
| `co_init` (`clock`) | 198–203 | 200–205 | 376–381 |

`apart` is the ordered square on Events 0, 1, 3, 4, including diagonals and
both orientations; there is no separate unconditional `distinct` root in
this window. The producer builds this square from `writes × writes`, then
appends `co_init`. The queue checker pins all 22 slots, the function, the
memory prefix, and the solver placement, rather than inferring missing
pairs from guard values. `co_init` is unconditional, including inactive
Event 4. The `apart` antecedent retains both guards, Event inequality, and
the ordered source location test.

`CommonCo.holds_of_check` proves the indexed equations using the same
`Mo.withClocks` interpretation and source clocks as MO, without model
clock values. Changing inactive Event 4's source clock to zero falsifies
its actual `co_init` root; tying Events 1 and 3 falsifies their live `apart`
root. Replay by applying `common-co-v1.patch` after the fence-helper patch,
then using `capture-typed-profile.sh --common-co`. CAT and enumerator
SHA-256: `e2c22519a3297ec54a43d09b901bfe63a5bf7fff6e062ad5934ab620247f07a3`
and `6e70b7387f08a5fe61dd900b1075234ec5d0979dcf69a13166e62e4127409dd5`.

## Reverse HB and its installed step grids

`Hb.indexed` reuses the paired verdict CAT and queue receipts, including
within-capture identity of every recursive operand, each `sb | sw` step,
and the `sw_prime` child of `sw`. It checks these 36-root families:

| Family | GenericModel slots | Memory slots | Pre-block solver ordinals |
| --- | --- | --- | --- |
| `hb!177` | 846–881 | 848–883 | 1024–1059 |
| `sw!178` | 882–917 | 884–919 | 1060–1095 |
| `sw_prime!179` | 918–953 | 920–955 | 1096–1131 |
| `sb!183` | 1062–1097 | 1064–1099 | 1240–1275 |

`Hb.holds_of_build` derives all 144 equations without root truth from the
resolved source bindings. `checkInputs` checks the exact initializer-edge
injection and the absence of source release heads (`REL`, `ACQREL`, or `SC`)
on the full carrier. That cut derives the installed literal-false
`sw_prime` equations, so the installed release-sequence definitions are not
premises. `sw` still uses the actual source ASW matrix; `sb` uses source PO.
This slice does not prove the installed definitions of the primitive PO/ASW
operands. The source positive closure gives the left-step HB recurrence
with guarded endpoints and guarded pivots. Independently, `Hb.rank_of_check`
certifies that every active `sb | sw` edge advances under the pinned Event
ranking; neither observed clocks nor the `sb | rf` rank are used. A fresh
release classification is rejected by the input check, and a backward
source ASW edge is rejected by the rank check.

The release-sequence equations and `hb!145` export remain outside this
slice.

## Joint satisfaction after filling the CO clocks

`ClockJoint.eval_preserved_of_build` proves that filling previously unset
CO clocks preserves every *successful* evaluation of the indexed AST. The
algebra extension preserves each defined application; induction on fuel
lifts this through every strictly evaluated argument. This does not assert
that previously failed evaluations remain failed.

`ClockJoint.holds_of_source` uses this transport for the 198 ordinary/PSC
verdict roots, 144 HB/step roots, 36 FR roots, 72 `sb_neq_loc`/`scb` roots,
and 72 fence-helper roots. It proves 36 MO and 22 Common clock roots directly
on that same `Mo.withClocks` interpretation. Each assertion stays in its
own attributed AST and queue receipt; the conjunction is not a claim of
one common capture or interchangeable indices. The operational regression
applies the joint theorem without evaluating roots as a premise.

## Raw Common PO/ASW definitions

The separate `--primitive-order` capture attaches both complete ordered
primitive grids from `Common.asserts_from_relation`. These are equalities
against fixed Boolean literals, with **no endpoint guards**:

| Family | GenericModel slots | Memory slots | Pre-block solver ordinals | RHS |
| --- | --- | --- | --- | --- |
| `po!152` | 108–143 | 110–145 | 286–321 | 9 true, 27 false |
| `asw!151` | 144–179 | 146–181 | 322–357 | 36 false |

The checker pins both slot windows and checks the typed relation symbol,
ordered Events, and literal RHS for every pair. `checkSource` compares
those literals with the independent raw `po` and `asw` matrices, including
inactive endpoints. Removing raw source `po(2,4)` or inserting raw source
`asw(4,5)` falsifies the corresponding indexed equation, even though Event
4 is inactive. `PrimitiveOrder.joint_of_source` proves the 72 additional
roots in the same `Mo.withClocks` interpretation as `ClockJoint`, keeping
all five receipts local to their own tables and queue indices.

Apply `primitive-order-v1.patch` after `common-co-v1.patch`, rebuild, and
replay with `capture-typed-profile.sh --primitive-order`. CAT and enumerator
SHA-256: `866082dc4edc2d33c6417a88ca9da10b8bfdac542021e135477a1863ce478b39`
and `d87403827c67825da2916513014c9a4e87d7fb2cbc949cb227da9d689e098d5b`.

## Builtin HB export

`--hb-export` co-captures the complete CAT `hb!177` recurrence and step
slice with all 36 builtin `hb!145` export equalities. The export window is
GenericModel 1098–1133, memory 1100–1135, and pre-block solver ordinals
1276–1311. Every exact typed export tree has the two endpoint guards and
uses the *same-table* left-hand application of its corresponding CAT HB
recurrence row. A reversed CAT HB operand is rejected even while the queue
and recurrence slice remain attached.

The source build now interprets the builtin export using the resolved
**distinguished** `.hb` binding, not a copy of a captured cell or the
ordinary name `hb`. `RC11.exported_hb_eq` proves it is the endpoint-guarded
source CAT HB. `HbExport.holds_of_build` reuses the checked recurrence proof
for this receipt and transports it to `Mo.withClocks`, then proves the
export equations there. `HbExport.joint_of_source` adds the export to the
prior bounded joint result. No indices are equated across receipts.

Apply `hb-export-v1.patch` after `primitive-order-v1.patch`, rebuild, and
replay with `capture-typed-profile.sh --hb-export`. CAT and enumerator
SHA-256: `2f25dd2106e56fd5fbfb163e4788149a5bd20edadc45e09672335253815348f3`
and `d67c01a42795dc69b8629fabb295e6ef2f8529a84a1e229141a77a4b1ee3678e`.

## Standalone ECO definitions

The existing `--eco-rows` CAT and Enumerator receipts include the 36
`eco!174` defining equations (GenericModel 738–773, memory 740–775,
pre-block solver ordinals 916–951), the full installed FR and MO grids,
and the 36 typed RF-map operands (not assertion roots). `Eco.indexed`
checks the three installed slot windows and pair multisets, the RF
inventory, and the exact typed tree and same-table operand identities
for each ECO equation. The body retains `rf | mo | fr | (mo ; rf) | (fr ; rf)`,
both endpoint guards, and every pivot guard in the two compositions.
Reversing the direct RF operand is rejected even with both dependency
grids and the queue attachment unchanged. Dropping an RF operand is also
rejected.

`Eco.holds_of_build` reuses the FR and MO proofs on this receipt and uses
the checked source selector for the RF operands whenever the guards are
live. The ECO proof reindexes the two pivot sums and reduces them to the
resolved source CAT binding, rather than assigning ECO independently.
`Eco.joint_of_source` adds the 36 ECO definitions to the prior bounded
joint result in one `Mo.withClocks` interpretation. The FR and MO grids
in this receipt are re-proved, not counted as new families or identified
with AST indices from another capture.

## Release-sequence definitions

`--release-sequence` captures the 108 installed equations plus a full
36-pair, typed RF-map inventory in one CAT table. The three complete
slot windows are checked with Enumerator agreement; index order within a
window comes from the receipt.

| Relation | GenericModel | Memory | Pre-block solver | Installed RHS |
| --- | --- | --- | --- | --- |
| `rs!180` | 954–989 | 956–991 | 1132–1167 | Guarded `rs_prime ; rfstar` |
| `rs_prime!181` | 990–1025 | 992–1027 | 1168–1203 | Literal `false`, all 36 |
| `rfstar!182` | 1026–1061 | 1028–1063 | 1204–1239 | Guarded `rf ∪ id ∪ (rf ; rfstar)` |

The checker matches both endpoint guards, each pivot guard, and the
same-table operands of the two compositions. The source interpretation
uses the resolved CAT bindings. For `rfstar` the least positive RF
closure plus active identity supplies the star recurrence, with RF
operands justified by the checked source selector wherever live. The
resolved `rs_prime` ends in `W & ~NA`; no active source Event meets that
filter on this reader. The empty tail proves the installed false grid
without checking its truth in a model. The `rs` proof evaluates the full
installed composition and reindexes its pivots against the source.
`ReleaseSequence.joint_of_source` adds all three grids to the same clock
interpretation. Making active writer 1 atomic falsifies the installed
`rs_prime(1,1)` root and fails the source cut; replacing an `rs` star pivot
fails wiring with the queue attachment unchanged.

Apply `release-sequence-v1.patch` after `hb-export-v1.patch`, rebuild, and
replay with `capture-typed-profile.sh --release-sequence`. CAT and
Enumerator SHA-256: `611cc6ad9964bb506148d42bd104684b0b1e38fae803c2e34adcd1d94133e9c6`
and `facc584b00c451c54605ff96862e09cf682f3ef5be2afede48d0b86c9d280420`.

## Race and conflict definitions (not UB)

`--race-rows` captures both complete defining grids and the CAT HB
recurrence slice in one receipt. The checker requires complete ordered
pair multisets and slot windows with Enumerator agreement. It does not
hardcode the pair-to-slot order.

| Relation | GenericModel | Memory | Pre-block solver |
| --- | --- | --- | --- |
| `race!165` | 414–449 | 416–451 | 592–627 |
| `conflict!166` | 450–485 | 452–487 | 628–663 |

Each conflict equation retains both writer literals and the ordered
`same_loc!154(a,b)` operand. The proof checks that every source Event is
in the prepared location domain `M`, including the inactive writer. It
uses the source location matrix, not observed address equality. Every
race equation retains both endpoint guards, the atomic-pair exclusion,
`tid!163(a) ≠ tid!163(b)`, the same-table conflict application, and the
same-table CAT HB applications in **both** directions. The source build
uses two labels for initial and ordinary Events; `checkThreads` checks
that inequality of these labels agrees with source externality on the
whole raw grid. Only equality of labels is interpreted here. The Common
assertions fixing native numeric thread IDs are not covered.

`Race.holds_of_build` proves the 72 definitions and co-captured HB slice
in `Mo.withClocks`, using `Hb.holds_of_build` on the same receipt. The
regression instantiates it alongside the earlier joint proof and rejects
wrong thread externality, altered writer/atomic classifications, and a
repeated forward HB operand in place of the inverse operand even with
the queue and recurrence intact. No assertion truth is a premise. This
result is neither a race-emptiness/UB verdict nor ordinary admission.

Apply `race-rows-v1.patch` after `hb-export-v1.patch` and replay with
`capture-typed-profile.sh --race-rows`. This mode does not apply the
release-sequence or ordered observer patches. CAT and Enumerator
SHA-256: `5ece261d4e3040e0344cbe846a88ffc67bfda8ce51b34427dd1e23f913b09056`
and `c872484b85c87fd884063bb518932a54db75421f78155ff7df6b31e8079b6ce0`.

## Numeric Common thread IDs

The separate `--common-tid` receipt attaches six unconditional
`tid!163(Event) = Int` roots. GenericModel slots 210–215 correspond to
memory slots 212–217 and pre-block solver ordinals 388–393. The check
requires the complete diagonal Event inventory, the Common slot window,
and Enumerator agreement. It matches the typed LHS, including the Event
constructor, and requires the RHS to be an **integer AST literal**, not
an expression with the same value or a model readout. The literals in
Event order are `[-1, 0, 0, 0, 0, 0]`, including inactive Event 4.

The example's `e` is the equivalence returned by the rooted
`projectEvents` join, not an order-preserving assumption. Using this
`e`, `CommonTid.checkPartition` checks `η.set .i (e a)` exactly at Event 0
and checks agreement of the two source classes with `η.rel .ext` on every
raw pair. The source build labels the initial class `-1` and ordinary class
`0`; the literal check confirms this choice numerically for this receipt.
Changing the ordinary label to the local tag `22` preserves source
externality but falsifies the installed `tid!163(E4) = 0` equation. This
is not a mapping of arbitrary local tags or a numeric thread-ID claim for
general multithreaded executions.

`CommonTid.joint_of_build` proves the numeric roots and the validated
race/conflict and CAT HB roots in the same `Mo.withClocks` interpretation,
with each receipt retaining its own table and slots. It proves no verdict.
Apply `common-tid-v1.patch` after `hb-export-v1.patch` and replay with
`capture-typed-profile.sh --common-tid`. CAT and Enumerator SHA-256:
`f5eadeaa4fc681b1985fa8cb9eb89353f632725b1558e6f4d6203ea52666026e` and
`c17b8b264675624f142a0617e16a44e48ab6b6a4615de0732e98b71a1974dfd6`.

## Checked historical iteration-0 UB/race receipt

This section concerns the immutable historical observer/tool closure at
[`e129692185f93572630996dcdbee0ed0fb2650e5`](https://github.com/hiloopai/silmaril-lean/tree/e129692185f93572630996dcdbee0ed0fb2650e5),
including its original Enumerator patch. The native observations below
refer to that closure, not the current extractor or runtime. The native
upstream pin alone does not identify the observer closure.

On native pin `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, the CAT
`undefined_unless empty race as racy` goes into `undefs_unless_empty`,
not `constraints` (`backend/bmc/bmc_cat.ml:645–648`). GenericModel's
installed list (`bmc_conc.ml:2490–2502`) consists of Common, ordinary
constraints, definition equations and HB export. The enumerator calls
`Solver.check solver []` (`1150–1170`). On SAT, extraction evaluates
applications with `Model.eval … false` (`2512–2517`), keeps positive cells
of the active product and drops pairs with **either** initial endpoint
(`2607–2649`). The `race_free` field tests whether all returned UB lists
are empty (`2673–2682`). The blocker only uses guard/RF/CO. There is neither
an installed no-race root nor a separate race assumption/query here.

Separately from the Lean proof, a read-only walk of all 1,315 solver roots
at function 484, iteration 0, before the first blocker found `race!165`
only in the 36 defining equalities at zero-based solver ordinals 592–627
(GenericModel 414–449; memory 416–451); conflict follows at 628–663.
This is native audit evidence, not a theorem about queue exhaustiveness.

The proof uses the existing Projected wire and checker, the co-captured CAT
and Enumerator files, and the rooted Event map. `Race.Extraction` matches
the typed race applications across their separate term tables, checks the
complete source-active square on `{0,1,2,3,5}` (diagonals included), and
checks the ordinary domain against the source initial class via `e`. It
computes the positive cells of the complete grid in `Mo.withClocks` before
applying the initial-endpoint filter, independently of the receipt bits.
The theorem proves permutation agreement with the returned relation and
agreement with `race_free` in the same interpretation as the installed
race/conflict/HB equations. It checks the exact singleton UB family in the
projection. The observer checks that this is the extractor's full UB name
inventory before serialization; Lean does not prove capture authenticity.
A flipped ordinary `(1,2)` bit with a correspondingly changed returned list
and flag passes Projected's internal check but fails source correspondence.
A mixed-bit filter control drops true pairs at either initial endpoint and
keeps only the true ordinary pair.

Two independent standard `--race-extraction` invocations of that historical
closure reproduced all 14 expected fixture streams byte-for-byte. The
historical `--race-rows` control matched its 13 applicable streams and emitted
no Projected receipt. These are repeatable historical native observations,
not current-stack integration results or a cross-environment determinism
claim. For historical reproduction, use the build instructions, complete
patch sequence and runner from the immutable source above; do not combine
its Enumerator with today's overlays or bypass source validation.

The retained co-captured CAT, Enumerator and Projected SHA-256 values are:

| Historical receipt | SHA-256 |
| --- | --- |
| `global-reader-branch-race-rows-cat-source-v1.sexp` | `5ece261d4e3040e0344cbe846a88ffc67bfda8ce51b34427dd1e23f913b09056` |
| `global-reader-branch-race-rows-enumerator-v1.sexp` | `c872484b85c87fd884063bb518932a54db75421f78155ff7df6b31e8079b6ce0` |
| `global-reader-branch-race-rows-projected-v1.sexp` | `e6cb284b4338d1630cdd656b72f6a27929fe1b163f2ba1c3ce0ae6d94932de86` |

This contribution retains the historical Projected bytes and checks their
conditional correspondence to the source interpretation. It adds no generic
runner mode and changes no existing runner behavior, native patch, pin,
fixture expectation or validation rule. The later Enumerator closure has
not passed this exact Projected fixture gate; historical success must not
be substituted for that missing current-stack result. In particular, the
current runner's rejection of an unlabelled historical stack is intentional.

The iteration-0 receipt correspondence establishes neither capture
authenticity, current extractor/runtime correctness, an all-model no-race
result, nor admission.

Other Common/non-CAT batches remain out of scope. This result establishes
neither capture authenticity nor whole-query adequacy.

## Joint ordinal inventory

`JointWindow.joint_of_build` checks the union of the Common TID,
race/conflict, and release-sequence definition windows: 186 positions at
388–393, 592–663, and 1132–1239. The inventory is a permutation of the
specified duplicate-free ordinals. Each entry uses its checked receipt's
memory start and local slot, and keeps its own typed AST and reference
for evaluation. The result evaluates every selected root to `true` in one
source-built `Mo.withClocks` interpretation. The operational regression
joins all three existing receipts and checks rejection of omitted inactive
E4 and duplicate TID entries. No native mode or fixture changes are needed.

These are previously proved roots, now with one ordinal inventory and
one denotation certificate. By itself this certificate does not join the
scalar/return interpretation to the CAT interpretation or establish capture
authenticity, a race verdict, UB, admission, or whole-query satisfaction.

## Shared scalar and CAT denotation

`Admission.SharedAlgebra.joint` transports 33 installed scalar roots (the
12 return-prefix, 18 store, and three decision roots) and evaluates the
original return to `specified_Int 23` in the same algebra that satisfies the
186-root window above. A typed application uses the source CAT denotation
when defined and otherwise uses the scalar denotation. The dispatch never
uses a receipt ID, root ordinal, or local AST index. Every successful CAT
replay is preserved by construction. For the scalar slice the checker
recursively compares the result of **every** application at its actual
arguments, including shared operators. Agreement transports the existing
root proofs; testing only the truth at each root would not suffice.

The regression inventories uninterpreted declarations by name, domain,
and range along the selected ASTs. The two selected cuts have no common
uninterpreted declarations, but the standalone scalar algebra can still
supply defaults for CAT-only declarations that it happens to implement.
In particular, scalar-first dispatch fails application agreement at CAT
ordinal 621 (`hb!177 : Event × Event → Bool`). The CAT-first algebra
preserves all 186 CAT roots, and its scalar transport check succeeds for
all 33 roots plus the original return. No fixture, observer, or native
solver request changes. This 219-root cut does not by itself cover any
other ordinals or establish a race, UB, or admission verdict.

## Expanding the shared root set

`SharedAlgebra.OrderWindow.joint` adds 724 previously proved roots to the
same algebra, without changing scalar or CAT coordinates. The roots use
receipt-local AST references and a checked permutation of these ordinals:

| Newly joined ordinals | Roots | Scope |
| --- | ---: | --- |
| 286–357 | 72 | Raw PO and ASW |
| 360–381 | 22 | Common apart and CO clock |
| 502–591 | 90 | `sb_rf`, `sc`, and ordinary diagonals |
| 664–1131 | 468 | PSC and dependencies, standalone ECO, FR/MO, CAT HB and SW grids |
| 1240–1311 | 72 | SB and builtin HB export |

The verdict receipt supplies CAT HB, FR, and MO once, even though their
rows recur in other receipts. The operational regression checks **943
distinct ordinals** in total, including every ordinal 502–1311, and the
original return still evaluates to `specified_Int 23`. This uses the same
partial algebra as the 219-root cut, not a separate order model.

`SharedAlgebra.RfWindow.joint` adds the two exact RF roots at 358–359,
bringing the total to **945** distinct installed roots. It uses the
ExactRF sidecar's typed trees, checks the full attachment to Admission and
the pre-block memory role/local slot in Enumerator's iteration 0, and
transports the older ExactRF proof by per-application agreement with the
same shared algebra. The regression rejects both a different E2 selector
and an E5 tree substituted at the unchanged E2 queue position.

### Reconciling the 66 address and Common roots

`SharedAlgebra.CommonWindow.joint` adds exactly 394–417 and 424–465 to
that 945-root cut. It fills `base_addr_1!138` and `addr_max!158` from the
pointer valuation; no allocator bound coordinates are supplied. At
ordinal 435 the raw ordered equation for `same_loc!154(E4,E3)` requires
false, while the old CAT location matrix gives true. Filling address
leaves alone therefore makes that root false. The new interpretation
computes the raw PNVI location RHS on **both** the row and the column
incident to inactive E4, using checked read/write classifications and the
base and maximum indices. It leaves every other location coordinate and
all CAT relation denotations unchanged. It does not reuse the scalar
`same_loc` readout as the new bit.

The kernel-checked replay rechecks each of the 945 prior roots and the
original return under this one resulting algebra. It proves truth at the
roots, not equality of changed intermediate operands. It also checks all
66 new roots: typed source syntax from ExactRF, PointerSupport,
WritePayload and SameLocation; whole-tree `SameTerm` against Admission;
and the role, within-memory slot, and pre-block occurrence from
Enumerator. The 1,011 ordinals are distinct and in bounds. The original
return still evaluates to `specified_Int 23`. Controls reject an
active-row mutation, either one-sided E4 correction, and insertion of a
different tree at the same Common position.

**Paired-capture boundary.** The committed Enumerator's typed referents
are for the return, tracked terms, and iteration outputs. None of the
66 Common slot identities has a typed referent. The check therefore uses
the typed sidecar-to-Admission join plus Enumerator's occurrence check,
not a direct typed-tree equality with Enumerator for these slots. If a
slot has a typed referent, the checker additionally requires a direct
whole-tree match to it; a synthetic wrong referent is rejected. Numeric
wire identities are not interpreted as AST indices. This does not prove
that two files came from the same native invocation.

### Guard and pointer BindLet support

`SharedAlgebra.BindSupport.joint` checks 21 guard-support producers at
136–143, 145–153, 155, and 157–159 and four pointer producers at 99, 156,
172, and 173. It uses the same algebra and the prior Common certificate.
Each guard root matches the entire queued typed guard form; each pointer
root matches its queued typed sidecar tree. Enumerator supplies the
iteration-0 BindLet role, local slot, and pre-block occurrence. The
committed receipt has no typed Enumerator referent at these positions;
if present, a referent must match the root directly.

Ordinal 99 was already covered by the return-prefix certificate. The
checker requires whole-tree equality across that overlap before
counting it once. Thus this cut adds **24 distinct roots**, bringing the
shared count to **1,035**. The regression rejects substituting another
true guard or pointer root at the same ordinal, and rejects mismatching
the already counted return-prefix tree at 99. The pointer producer at
172 denotes a named-base alias; it does not check allocation bounds
at 170–171 or the PNVI trailer.

### Binary exponentiation setup

`SharedAlgebra.BinaryPowers.joint` adds the 33 original `binary` roots at
60–92. The opt-in `capture-typed-profile.sh --enumerator-binary` mode serializes
those already observed installed roots in Enumerator's typed DAG, using the
same AST identities as the original batches and pre-block queue. The default
`--enumerator` receipt is unchanged. The observer neither adds assertions nor
reads a model for these typed records.

Each root must be the typed equality `__bmc_builtin_bin_exp!0(i) = 2^i`,
with integer domain and result, for the exact local slot `i` in 0–32.
The previous algebra leaves all 33 coordinates undefined. A fallback gives
them their mathematical values and preserves every previously successful
application; the Lean proof lifts that preservation through the old typed
DAGs, including the original return. An omitted root or a different true
power equality at the same slot fails the check. The combined inventory
has **1,068 distinct ordinals** and still returns `specified_Int 23`.

### Dependency definition grids

`SharedAlgebra.DependencyGrid.joint` adds 108 roots at 178–285: `addr_dep`,
`data_dep`, and `ctrl_dep`, each over all 36 ordered pairs. It maps the
upstream action IDs to the rooted typed sites and derives the relation bits
from the Lean Preexec graph. It separately checks the projected dependency
producer lists, their complete pair inventory, and each actual installed
Boolean equality in the order used by Cerberus (positive edges first,
then the complement). In particular `ctrl_dep(2,4)` holds even though E4
is inactive. This grid is not a guard-filtered CAT relation.

The opt-in `--enumerator-dependencies` capture mode records those original
memory-slot ASTs and their pre-block identities in the typed Enumerator DAG.
The observer does not change installation or read truth from a model.
The checker compares each full typed tree and evaluates it under the
source-derived extension, preserving all previously certified values and
`specified_Int 23`. It rejects dropping the inactive control edge and
substituting the distinct true `ctrl_dep(2,3)` equality at its slot. The
shared inventory now has **1,176 distinct ordinals**.

### Target implementation setup

`SharedAlgebra.TargetImpl.joint` checks all 60 original `impl` roots at
0–59. The opt-in `--enumerator-impl` mode checks the pinned target and
compares the left-hand AST identity of each original installed equation
with its actual `ImplFunctions` map entry before recording typed DAG
referents. The checker matches each full typed equation against the
pinned type inventory and the formulas for minima, maxima, byte sizes,
and signedness. The producer uses `8 * sizeof` and two's complement;
its `bool` maximum is 255, not a statement about the C `_Bool` value range.

The older scalar algebra supplies defaults for nullary integers and
Booleans, so adding a fallback directly does not suffice. The checker
masks only conflicting typed target coordinates, rechecks every prior
root and the original return under that restricted base, then adds the
producer values by fallback. The proof lifts successful evaluations
through this last step. It does not claim pointwise preservation at the
masked coordinates.

Overlapping slots 2 and 18 must match the earlier return-prefix trees
and the `impl` batch, slot and pre-block occurrence identities in the
Enumerator receipt. The two receipts' local AST indices are not compared
as global identities. Counting each overlap once adds **58** ordinals,
for **1,234 distinct roots** with return `specified_Int 23`. Controls
reject a wrong `bool` maximum, swapping two true same-valued equations,
a missing root, mismatched overlap trees/identities, and a substituted
original return.

### Remaining Common action fields and RCU relation

`SharedAlgebra.CommonRest.joint` adds the six `aid` equalities (382–387),
six `memord` equalities (418–423), and the 36 `crit` equalities (466–501).
The rooted emission/site bindings supply the native action IDs. Their
checked action paths select NA loads and stores, or create (a native
Memop, which `memorder_of_action` maps to NA). For `crit`, `noRcu` checks
that the rooted carrier is complete and that its events and all raw PO
endpoints have order NA. Under this checked predicate the partial
interpretation sets `crit` to false and the checker matches and evaluates
all 36 original typed `crit` equations in that interpretation. This
certifies those captured equations, not correspondence with the native
`compute_crit` algorithm, which is a separate unproved claim.

The opt-in `--enumerator-common-rest` mode records the actual original
installed ASTs at the corresponding memory slots. The check matches their
ordered pre-block occurrences and full typed trees, including inactive E4.
None of the 48 getter/relation applications (or the `NA` constructor)
was previously defined in the shared interpretation. The new coordinates
are a fallback, preserving prior certified values and `specified_Int 23`.
Dropping an action or a root, or replacing a tree with a distinct true
equation at the same slot, fails. The union has **1,282 distinct roots**.

### Remaining non-allocator BindLets

`SharedAlgebra.BindTail.joint` adds 26 original BindLet occurrences in the
unchanged algebra: ten literal `true` slots, eight signed range clauses,
and eight integer-variant, guard, or accessor clauses. The opt-in
`--enumerator-bind-tail` mode captures typed referents directly from the
installed queue. The checker matches their pre-block role and occurrence,
compares the entire tree with the previous Admission table at that slot,
and evaluates both trees. The ten literal slots share one AST identity
but each is counted by its own ordinal. Omitting one or substituting a
separate true term at an unchanged slot fails the check.

The prior certificate is reused without changing any interpretation entry
or the original `specified_Int 23` return. Within 0–1314 the checker
verifies the exact complement, not just its length.

### Seven installed PNVI roots

`SharedAlgebra.PnviSeven.joint` adds the remaining seven original
assertions. `--enumerator-pnvi` records the actual named metadata at the
three producer phases and requires allocation ID, size, alignment, limit,
and base AST identity to agree across them. It records typed pre-block
referents from the ordered installed queue, not model values.

| Ordinals | Original producer and phase | Enumerator root identity / term |
| --- | --- | --- |
| 170–171 | `bind_create_helper`, original BindLet max/min equations | `159/800`, `160/805` |
| 176–177 | `do_create`, memory prefix atomic/dynamic equations | `164/807`, `165/811` |
| 1312–1314 | `metadata_assertions`, PNVI trailer alignment, positivity, address limit | `1300/813`, `1301/816`, `1302/817` |

The metadata base (`1309/804`, receipt-local) must be the same named base
as the checked initializer alias at 172. The algebra derives bounds and
create flags from the joined signed-int allocation, not from a multiplier
or model projection. Separately, the arithmetic witness for the fresh
multiplier is `82160 / 4 = 20540`. The old scalar default at that single
coordinate is masked; the allocation metadata and base do not change.
Each of the seven exact typed roots must match its role, local slot and
pre-block occurrence and evaluate to true. All 1,308 earlier attached
root references and the very same return term are re-evaluated under the
resulting interpretation.

The inventory checks each ordinal 0–1314 exactly once. This is a single
**partial typed interpretation of all 1,315 original pre-block roots**
with `specified_Int 23`. It is not total SMT adequacy, capture
authenticity, UB extraction, ordinary admission, blocker correctness, or
post-pop VC replay.
