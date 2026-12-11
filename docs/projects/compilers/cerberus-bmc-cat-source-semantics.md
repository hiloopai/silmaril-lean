# Source elimination from the exact queued RC11 slice

`CatSource.Semantics.selected` is a conditional consequence for the exact six-row writable-global branch with comparison literal `17`. It interprets the installed roots identified by the [CAT trace](cerberus-bmc-cat-source.md), using the existing exact Common RF/guard/type/loaded interpretations and extending that **same** valuation with the CAT relation and clock functions. Unlike the toy test models, the theorem does not define those functions as chosen graph edges or as least fixed points.

## Premises and result

The inputs are a linked CAT/RF observation, the exact RF, PNVI pointer and write observers, and linked signed target bounds. The theorem requires satisfaction of all selected installed CAT roots, the two exact RF equations and their Common guard/type/read-value definitions, the actual pointer support and write payload assertions, the ordered `same_loc` equations, target setup, and the installed guard decision slice. All use the same valuation. `k.shape.body.compare = 17` is an explicit typed-profile premise. The CAT extension does not ask for truth of non-installed mapping references. It takes no hypotheses assigning the guard decision or either source.

`coInit_eval` identifies the full Boolean result of the actual attached
[`co_init` equations](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L961-L970)
for all six Events: clock zero for Event `0`, strict positivity for the other
five, independent of activity. `coInit_checkClock_iff` transfers that result
to `BaseWitness.checkClock` given a reindexing with matching initial tags
and exact clock operands. The admitted two-read regression uses the rooted
Event equivalence, checks the initial tags, and derives every local clock
check from `Admission.sound` on the same table. Strict lookups confirm all
six cells `[0, 1, 1, 2, 2, 1]`, including inactive Event `4` (GenericModel
slot `202`, absolute queue slot `204`). This clock-only test does not change
the blocker decoder or construct a passing report.

The source-selection proof first transports truth of each attached DAG root to its entire checked typed tree, then uses just the required constituent. Actual `po` facts and guarded `sb` imply the direct `hb` constituent; no closure interpretation of `hb` is needed. The two actual clock inequalities exclude an active future arm as the guard source. Initial clock zero and positive prefix clock give a `mo` edge through the actual ordered initial-to-prefix write/write location bit. The `fr` witness through that edge would violate the prefix coherence diagonal. The remaining source is prefix row 1, so the existing RF consequence gives guard `17`. The actual guard-slice theorem, with the actual signed target range, now makes yes active and no inactive.

For the result read, the proof uses **both ordered** prefix/yes write/write location bits from the exact location clauses and active PNVI footprint proofs. The actual distinct-clock root excludes equality. A reverse clock order gives `mo(3,1)`, then `eco(3,1)` and a violation of `coh(1,1)`. Thus prefix-to-yes clock order is strict, and the installed `mo(1,3)` equation yields forward modification order through the actual `co` mapping (under the two active endpoint guards). Initial-to-yes and prefix-to-yes modification order supply the two `fr` witnesses that would violate the yes-arm coherence diagonal if the result were read from either old source. Result row 5 must read from yes row 3, giving loaded value `23`. These are statements about the primitive loads, not yet about the upstream return expression.

## Evidence and boundary

The exact selected-root evaluator accepts both toy yes valuations with different clocks/unused selector interpretations. It rejects isolated-RF-valid initial/stale choices on the unchanged CAT slice and rejects tied or reverse prefix/yes clocks. The tests retain SAT if the relevant coherence root is removed, or for the initial guard if a write/write location bit is forged; the actual ordered `same_loc` observations reject that forgery. These controls check the exact evaluator, not upstream model existence. The proof itself uses neither Z3 UNSAT nor these toy models.

The unmodified pinned enumeration reports one consistent execution returning `23`; no `31` is observed. The theorem shows what follows **if** the admitted slice is satisfied in a shared valuation, not that the run's actual model has been transported to it. It does not prove whole CAT/VC parity, initialization or PNVI allocator validity, Raw adequacy without its existing premises, or completeness of enumeration. The [same-model receipt design](cerberus-bmc-enumerator-receipt.md) describes the required next observation, including original queue identity and a separate return/execution join.
