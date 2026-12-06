# Queued RC11 clauses for scalar source elimination

This is a selected structural trace for the pinned writable-global branch. It extends the [exact RF capture](cerberus-bmc-exact-rf.md) after the [local RF consequence theorem](cerberus-bmc-exact-rf-semantics.md). The [CAT consequence theorem](cerberus-bmc-cat-source-semantics.md) interprets this slice in Lean. It does not derive graph edges from source order, solver truth, or DOT.

## Capture authority

The observer records Common `po`, distinct-clock and clock-initialization roots, and GenericModel constraint and binding roots at their constructors, with the actual pair of actions and binding/constraint name. For every installed root the observer checks unique AST membership in GenericModel's returned list and the same AST identity at the appended queue position. It also records the actual builtin `rf` and `co` applications on the selected pairs as non-asserted mapping references. Those refs must occur in the required `fr`/`sb_rf` roots and as the literal builtin operand of `mo`, respectively. The same six Event constructors, Common equations (including the previous two exact RF assertions), declarations and term references are an unchanged prefix of the new wire. CAT extends the table without renumbering it; `CatSource.link` checks that prefix against the linked RF observation.

There are 54 selected queued roots and 15 mapping refs. `CatSource` checks their exact ASTs, including n-ary composition over all six guarded intermediate events, endpoint activity, comparison direction, the `fr` identity subtraction, and the full `eco` union. The CAT `hb!177` in `coh` and its recursive equation are distinct from the builtin `hb!145` export. The trace needs only the direct `sb` disjunct of `hb` for the implications below; it does not infer a least fixed point or claim complete CAT parity.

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
