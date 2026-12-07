# Queued RC11 clauses for scalar source elimination

This is a selected structural trace for the pinned writable-global branch. It extends the [exact RF capture](cerberus-bmc-exact-rf.md) after the [local RF consequence theorem](cerberus-bmc-exact-rf-semantics.md). The [CAT consequence theorem](cerberus-bmc-cat-source-semantics.md) interprets this slice in Lean. It does not derive graph edges from source order, solver truth, or DOT.

## Capture authority

The observer records Common `po`, distinct-clock and clock-initialization roots, and GenericModel constraint and binding roots at their constructors, with the actual pair of actions and binding/constraint name. For every installed root the observer checks unique AST membership in GenericModel's returned list and the same AST identity at the appended queue position. It also records the actual builtin `rf` and `co` applications on the selected pairs as non-asserted mapping references. Those refs must occur in the required `fr`/`sb_rf` roots and as the literal builtin operand of `mo`, respectively. The same six Event constructors, Common equations (including the previous two exact RF assertions), declarations and term references are an unchanged prefix of the new wire. CAT extends the table without renumbering it; `CatSource.link` checks that prefix against the linked RF observation.

There are 54 selected queued roots and 15 mapping refs. `CatSource` checks their exact ASTs, including n-ary composition over all six guarded intermediate events, endpoint activity, comparison direction, the `fr` identity subtraction, and the full `eco` union. The CAT `hb!177` in `coh` and its recursive equation are distinct from the builtin `hb!145` export. The trace needs only the direct `sb` disjunct of `hb` for the implications below; it does not infer a least fixed point or claim complete CAT parity.

## Complete installed `coh` inventory

A read-only replay using `coh-coverage-v1.patch` adds the three diagonals that
were installed but omitted by the source-elimination observer. The six
GenericModel indices are `408`–`413` in Event order; their absolute
`mem_bindings` slots are `410`–`415`. The new roots for Events `0`, `2`, and `5`
are at absolute slots `410`, `412`, and `415` (wire terms `480`, `522`, and
`585`). The observer checks unique membership by live AST identity and
identical AST identity at the installed slot. The original selected slice
and all its earlier wire artifacts are unchanged.

`CatSource.checkCohCoverage` requires the earlier typed selection plus
exactly the six diagonals, with unique slots and each full typed tree. Each
root negates the endpoint guard conjoined with the disjunction of all six
guarded `hb!177(i,j) ∧ eco!174(j,i)` pivots. The checker rejects both a
missing Event `2` root and its replacement by the real Event `5` term with
unchanged slot metadata. This checks installed coverage only: it neither
admits the additional roots into the existing model interpretation nor
identifies the installed recursive `hb` with Lean's finite closure.

After applying `cat-source-v1.patch`, apply
`tools/cerberus-bmc/coh-coverage-v1.patch`, rebuild on the same pin, and run
`tools/cerberus-bmc/capture-typed-profile.sh --coh-coverage OVERLAY NEW_OUTPUT_DIRECTORY`.
Two independent extended replays matched byte for byte, and the unextended
run of the same binary matched the old selected fixture.

- `global-reader-branch-coh-coverage-v1.sexp` SHA-256: `06433e6678e9ab4d7cf4b158f9db5a90ace072c2c59b0c8744aa15e286ce7665`
- `coh-coverage-v1.patch` SHA-256: `008186450d33fa3842270b429b03aab99a2dd96f940c4ee7cb480f98629ea7e9`

## Complete installed CAT `hb` equations

`--hb-rows` retains the six coherence diagonals and all 36 pairs of each
installed `hb`, `sb`, `sw`, and `sw_prime` equation family. The CAT `hb` span
is GenericModel slots `846`–`881`, absolute `mem_bindings` slots `848`–`883`.
As above, the observer checks live AST identity at construction and at the
installed position. `CatSource.HbRows.check` also checks the exact trees and
slots, matches each base and recursive step's `sb` and `sw` operands by DAG
index to the installed left-hand sides, and joins the recursive and coherence
uses to those of CAT `hb!177`, not the builtin `hb!145` export. The controls
reject a missing `hb(0,1)` equation, an operand swap, and substitution of the
builtin export. This does not admit model cells or prove closure or a rank.

Apply `tools/cerberus-bmc/hb-rows-v1.patch` after the coherence coverage patch,
rebuild, then run `tools/cerberus-bmc/capture-typed-profile.sh --hb-rows OVERLAY NEW_OUTPUT_DIRECTORY`.
Two extended captures matched byte for byte.

- `global-reader-branch-hb-rows-v1.sexp` SHA-256: `c64f61054304d2a7a8d7d9481899c38c9c972cebd88e6a5ca45e6ac1f6f63b95`
- `hb-rows-v1.patch` SHA-256: `fd47af7a9f9e7c6179d5d9af8db920580ca2e59ddd19caac08553302364c4965`

## Strict same-iteration `hb` projection

Apply `tools/cerberus-bmc/hb-projection-v1.patch` after the `--hb-rows`,
enumerator, projected, return, and admission patches; rebuild and run
`capture-typed-profile.sh --hb-projection OVERLAY NEW_OUTPUT_DIRECTORY`.
The hook runs on the original model before extraction and before completing
revalidation. It checks each selected root against the installed memory and
pre-block solver slots by live AST identity, then reads its left-hand side and
root with `Model.eval ... false`. An unassigned or non-Boolean result is not
an edge value. The ordinary observers and assertions are unchanged.

`Admission.HbProjection.check` joins the function and iteration to a checked
queue and one `Admission.check` table. It checks all six guards, the complete
typed active `po` and `asw` grids against that table, and exact active pair
coverage for the CAT readouts. It checks strict equality of those bits to the
CAT left-hand sides, and matches all 144 typed defining roots to the admission
slice by solver ordinal before checking their strict truth. On this capture (function `484`, iteration
`0`), the five active Events yield 100 reads. A strict rank and the checked
active recurrence imply positive closure of the installed `sb | sw` bits
via `closure_of_check`. This is a bounded result on supplied receipts; it is
not an independent proof of capture authenticity, `eco`, `coh` equivalence,
reverse model extension, or solver parity.

SHA-256 for `hb-projection-v1.patch`:
`528f3077b4243ae9aa8f43af596323dd2496cbfd410f2a33ab4453c87012cd2b`.
SHA-256 for `global-reader-branch-hb-projection-v1.txt`:
`bd91dffd5824c2f32669552d64740b56ba4a99302cc0ddabe3e55a6c3b959dac`.

## Installed `eco` on one admitted active cut

Apply `tools/cerberus-bmc/eco-rows-v1.patch` after the HB-row and admission
observer stack, rebuild, and run `capture-typed-profile.sh --eco-rows OVERLAY
NEW_OUTPUT_DIRECTORY`. The observer retains all 36 pairs of `eco!174`,
`fr!175`, and `mo!176`, and the two builtin `rf`/`co` maps (operands, not
installed roots). No assertion is changed. Outside the candidate domains,
20 `mo` rows and 24 `fr` rows have literal-false right-hand sides. The
remaining rows retain endpoint guards; compositions retain pivot guards.
The checker joins `fr` to reversed `rf` followed by forward `mo`, and `eco`
to forward `rf`, `mo`, `fr`, `mo ; rf`, and `fr ; rf`. All six retained
`coh(a,a)` rows are joined to `hb(a,k)` and `eco(k,a)` by DAG index.

`Admission.EcoProjection.check` checks all 108 defining roots and six
coherence roots by pre-block ordinal, typed term, and strict evaluation.
On function `484`, iteration `0`, every row of `mo`, `fr`, and `eco`
agrees with the matching pinned CAT binding evaluated on the strictly read
builtin maps and Common guards, including the inactive Event `4`. This does not transport the RF or coherence inputs of a
separate local witness.

- Expanded CAT source SHA-256: `c00668f0f9c14902c711a4b67d7509ddb6e888511aaf8efb4c8651c0d7d2343f`
- `eco-rows-v1.patch` SHA-256: `9956c1569d9e5cb96b150d959be28d48e2d8cee04b7f4901e28f932fb7a3bcca`

## Source coherence on the combined receipt

With both observer patches applied, `--eco-coherence` additionally captures
the 100 ground HB-family bits before completion at the original checkpoint.
The resulting `global-reader-branch-eco-hb-v1.txt` (SHA-256
`bd91dffd5824c2f32669552d64740b56ba4a99302cc0ddabe3e55a6c3b959dac`) is
checked against this run's expanded admission receipt. The verifier restricts
only the CAT-entry index for the HB verifier, retaining the same ordinal
namespace, queue, typed terms, and admission table. No earlier HB-mode model
is used.

`CohProjection.cells_of_check` exposes active-pair agreement with the pinned
source evaluator's named `hb` and `eco`. `closure_of_check` retains the
ranked-closure result for the same `hb` bits. The six installed root values
are separately checked against the guarded composition of the installed
matrices; `coherence_of_check` transports absence of a bad diagonal to
`RC11.coherence` in the environment built from this receipt. A control
substitutes the true Event `2` root at the installed ordinal for Event `0`.
The ordinary admission table is unchanged, but the typed root join rejects it.

The source primitive inputs are `rf` and `co` from strict evaluation of the
captured builtin map terms, plus `po`, `asw`, and `loc` (the ordered
`same_loc` cells) from the typed projected execution. Its active grids are
checked against the same admission table, not an independent local graph.
`rf_inv` and `id` are computed by CAT from `rf` and event equality. The
Common guard determines activity, projected event tags give `R` and `W`,
Event `0` is the checked initial event, and the checked active orders are
non-atomic. Other primitive relations and classifications are unused by the
selected coherence dependency cone. No primitive relation is identified with
an independently generated witness graph in this theorem, and there is no
reverse model extension claim.

## Coherence transported to the reconstructed local candidate

`Cat.RC11.CoherenceSupport.coherence_eq` preserves the actual pinned
coherence matrix under an Event equivalence. Activity must agree everywhere;
`po`, `asw`, `loc`, `rf`, and `co` need agree only on active pairs. On active
vertices the required classifications are `R`, `W`, `I`, `NA`, release,
acquire, acq-rel, and seq-cst; the evaluator derives `M`, `rf_inv`, and `id`.
The proof uses the actual prepared bindings from `sb` through `eco`. It
transports guarded composition pivots by the equivalence and guarded positive
paths by reindexing their edges. Visibility is only a report filter, not a
coherence input. No conditions on other primitive relations are imposed.

`CohProjection.local_coherence_of_check` uses this support theorem to derive
the local coherence judgement from the six installed roots. The regression
checks the support against the independently reconstructed canonical
pre-execution candidate used by the active RF/CO comparison, without
replacing any of its primitive inputs by receipt observations. All five
relations and all required classifications agree on this cut. An active
`po(1,2)` mutation is rejected; consistent renumbering, changing visibility,
and changing outgoing cells at inactive Event `4` leave support intact. The
result concerns this source coherence judgement only, not a full report,
whole-queue parity, or model extension.

## How the selected clauses exclude sources

The following traces describe implication paths in the checked formulas. The Lean consequence theorem composes them with satisfaction in the shared valuation, using the guard decision to specialize result-read elimination to the yes arm for this fixture. The six-event/type/guard restriction comes from the RF theorem. The `co` steps additionally use the actual ordered same-location equations and active PNVI footprints; the RF clause's read/write location bit alone would not justify write/write location.

| Candidate | Exact clause path |
| --- | --- |
| Guard 2 from an active arm 3 or 4 | The captured `po(2,arm)` and guarded `sb` equation activate `sb_rf(2,arm)`. The actual `rf_inv(2)=arm` test in the opposite implication activates `sb_rf(arm,2)`. Both strictly order the same two `sb_rf` clocks in opposite directions. GenericModel slots for `2→3, 3→2, 2→4, 4→2` are `344,339,343,333`. |
| Guard 2 from initial 0 | Clock 0 is zero and prefix clock 1 is positive (`198,199`). The actual co mapping and `mo(0,1)` (`824`) give a `fr(2,1)` witness through source 0 (`784`); `eco(2,1)` (`760`) includes it. `po(1,2)` (`111`) gives `sb` then CAT `hb(1,2)` (`1089,873`). The `j=2` summand violates `coh(1,1)` (`409`). |
| Result 5 from initial 0 | Use the zero initial clock and positive active-arm clock for `mo(0,arm)`. The chain is `fr(5,arm)`, `eco(5,arm)`, and `hb(arm,5)` from the actual arm-to-result `po` and `sb` equations. The `j=5` summand violates `coh(arm,arm)` (`411` or `412`). |
| Result 5 from prefix 1 | `apart(1,arm)` (`191` or `190`) disallows equal clocks. A reverse clock order would give `mo(arm,1)` and direct `eco(arm,1)`, contradicting `coh(1,1)` via the checked `hb(1,arm)`. Forward `mo(1,arm)` then supplies the stale-source witness in `fr(5,arm)` and `eco(5,arm)`, again conflicting with `coh(arm,arm)`. |

These are source-elimination implications, not a construction of a model. Once the guard source is restricted to prefix, its value is `17`; the existing decision theorem can then rule out the false branch for this exact comparison. The pinned `--bmc_all_execs` replay reports **one consistent execution and return `23`**, with no `31` outcome in that run. This count is an observation, not a theorem of exhaustive extraction or of all execution schedules.

## Controls and replay

`BmcCatSource` checks the linked wire and rejects missing edges or constraints, stale queue indices, reversed clocks, omitted intermediate terms, a substituted exported `hb`, and attempts to treat mapping refs as installed assertions.

`--cat-source-probes` optionally tests actual deletion counterexamples in fresh Z3 solvers. The isolated slice contains the selected CAT roots, the 38 Common terms, the 36 captured same-location equations, the actual simplified BindLets and the actual target setup. It does not replace or modify the enumeration solver. In each case below the intact probe reports `unsat-status`; deleting the one named root yields a SAT model re-evaluated against every retained assertion and forced choice:

| Forced read choice | Removed actual root |
| --- | --- |
| Initial supplies guard `18`; result selects no arm | `coh(1,1)` or, in a separate probe, `po(1,2)` |
| Future no arm supplies guard `31` | `sb_rf(2,4)` |
| Prefix supplies result with yes arm active | `coh(3,3)` or, in a separate probe, `apart(1,3)` |
| Initial supplies result with yes arm active | `coh(3,3)` |

The mutation models show that the listed roots matter in this **selected slice**; they do not establish that removing a single assertion suffices in the full CAT queue. UNSAT is reported as solver status only, not a proof.

Apply `tools/cerberus-bmc/cat-source-v1.patch` after the exact RF patch on a pinned disposable overlay, rebuild, and run `tools/cerberus-bmc/capture-typed-profile.sh --cat-source OVERLAY NEW_OUTPUT_DIRECTORY` (or use `--cat-source-probes`). The positional checker takes `cat-source.sexp` after `rf.sexp`. Same-model return/execution extraction remains separate.

- `global-reader-branch-cat-source-v1.sexp` SHA-256: `f9a8d3a57bcf109ae168b2a8676c881d7bbfef2181ce09c40696d47eb64ef700`
- `cat-source-v1.patch` SHA-256: `9664573a075c503a03a5c65975faf2bcec371b25b9be34bdb0b7e0ea7aa8aafa`
