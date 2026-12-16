# Same-model GenericModel projection

The opt-in `tools/cerberus-bmc/projected-v1.patch` follows `enumerator-v1.patch` in the disposable Cerberus overlay. It leaves candidate generation, solver requests, and the existing captures unchanged. The hook runs in `GenericModel.extract_execution`, on the execution being returned, before rendering or blocking. It uses the enumerator's own model and checks its additional reads without completion, then checks agreement with completion in the existing revalidation path.

The source table includes **all six** source actions, including the initial store and the inactive alternative. It joins the actual action and Event maps to the corresponding Common capture by action ID, Event AST, raw guard, pointer and primitive payload, rather than recovering an action from an edge or a satisfying value. The observer reads the Common guard for every row and compares it to the original guard evaluation. For every active action it compares the actual extracted base, wrapped payload, action kind, signed-int type, non-atomic order, aid and tid. Typed terms are retained for those reads and for the address maximum, primitive payload, coherence clock and read selectors. The action and thread inventories are checked before and after removing the initial thread.

`--ordered` applies the separate `tools/cerberus-bmc/ordered-v1.patch` after the projected observer and enables an `ordered.sexp` output from that same observer call. It retains the live Event term for each action, the projected action order, the raw `po`, `asw`, `rf` and `co` lists, the function key, the enumerator iteration and the race-free bit. The observer has already checked the Event-map association and the same SAT model before this output is written. It performs no new solver check or model read. The Lean regression joins the Event terms to the actual projected source rows through the existing occurrence IDs, requires the enumerator ordinal and unique relation-family order, and rejects a wrong ordinal, reversed RF list or altered action order. The checked branch fixture records active order `[5,3,2,1,0]`, projected order `[5,3,2,1]`, RF `[(1,2),(3,5)]`, MO `[(0,1),(0,3),(1,3)]` and `raceFree = true`.

For Common `po` (emitted as `preexec.sb`, **not** the CAT `sb` with initial edges), `asw`, builtin RF and builtin co, the observer evaluates every ordered active pair, including diagonals. It compares equality to the extractor's pre-projection lists and to the returned lists after removing all edges incident on the initial thread. RF endpoints are write-to-read, co endpoints older-to-newer by clock. The projection's SC list is empty. Complete active-pair readouts of ordered `same_loc` and builtin dependencies are retained. The actual `exdd` output names and projected binary relations are checked (`addr`, `data`, and the `race` UB relation in this capture), along with `race_free`. Control dependence is a builtin readout, not an `exdd` output. Location names and allocation-printing metadata are not checked, and no numeric address is identified with a Raw address.

The observed active IDs are `[0,1,2,3,5]`, and the emitted IDs are `[1,2,3,5]`. The six ordinary `po` edges are unchanged by removal; `asw`, `addr` and `data` are empty and active `ctrl` is `[(2,3)]`. RF is `[(1,2),(3,5)]` in both views. Co is `[(0,1),(0,3),(1,3)]` before removal and `[(1,3)]` afterwards. All 25 ordered active pairs are same-location. The returned `exdd` relations and race relation are empty.

The observer compares the **actual** `execution.z3_asserts` conjunct sequence by AST identity to the lists of literals selected at the extractor site. It also checks the inventory and orientation of those operands against the active-pair evaluation: five positive guards, two positive RF edges and three positive co edges (including two from the initial action). The enumerator separately checks the installed negation. This is a **positive-edge blocking projection**, not a graph-equality predicate: it does not test inactive guards for falsity, absent RF/co edges, or address/payload equality. A terminal `unsat-status` after this block is not proof of coverage or exhaustive enumeration.

The nearest ordered consumer is the blocker/readout boundary. `GenericModel.extract_execution` builds the blocker as `guard_asserts @ rf_asserts @ co_asserts`, and the existing observer checks those AST roots in that sequence. A relation-list permutation leaves CAT membership unchanged, but it can detach a serialized edge from its observed Event pair when a downstream consumer treats the list position as provenance. The ordered sidecar therefore preserves sequence for audit and rejects permutations in the bounded regression. No current generic CAT theorem requires list order for membership, so this sidecar does not change library ordering or claim an ordering theorem.

## Pointwise Common read binding

The existing [memory-assertion observer](../../../tools/cerberus-bmc/memory-assertions-v1.patch)
records `rval_asserts` for the actual `Load` rows; the
[exact-RF sidecar](../../../tools/cerberus-bmc/exact-rf-v1.patch) retains the
row-indexed installed assertion references. `ReadBinding.realizes_of_clause`
uses one such `rval` reference, verifies its exact Event and load SSA syntax,
and transports its satisfaction to the projected Event accessor and primitive
under the same valuation. It assumes neither the reported evaluation results
nor a successful whole-receipt admission. The test decodes a sampled valuation
and uses the actual Common guard-load and result-load assertions independently;
wrong-row syntax and a valuation falsifying the selected clause are rejected.
`ReadBinding.activatesArms` continues from the same projected guard load
through the exact queued conversion and comparison slice. With a specified,
in-range signed input, the two matched Common guard assertions force the
Event activity of arms 3 and 4 to be `read == literal` and its negation.
`activatesProjectedArms` additionally resolves the actual projected guard
accessor of each Event and proves those terms evaluate to the same bits.
The test uses the actual queued guard capture and selected Common rows and
rejects a different arm clause, a false assertion, or a swapped projected
arm accessor. `guardPremises_of_linked` derives these premises from the
existing linked typed branch and attributed RF, pointer, write and target
assertions. In particular, it derives a specified in-range read rather
than assuming an observed numeral: the selected initial-write case uses
the RF range constraint, and each ordinary source has its checked literal.
The existing exact-RF tests exercise both cases, including the synthetic
false branch. The remaining boundary is generation of the linked assertions
and satisfaction in a shared valuation, not construction of another fixture.
For the installed six-row reader, `Admission.linkReader` runs the existing
bounds, location, pointer, write, RF, CAT, return, and projected load checks.
`ReaderLinks.result` combines those attachments with checked projection and
admission of the same iteration: in its one valuation the guard load is
`17`, arm 3 is active and arm 4 is inactive, and both the projected result
load and original return evaluate to `23`. `ExactRf.guardRval` builds the
expected Common `rval` syntax before inspecting the Common AST, using the
emitted action ID resolved by the typed occurrence link and the SSA operand
from that linked guard slice. `attachGuardRval` checks the resulting Event,
SSA and clause against the installed row and fixed-profile slot 246. This
still takes the emitted operand and queue layout as inputs; it does not
prove the pinned emitter allocates that SSA symbol or installs that root.
`CommonQueue.scalarRvalAt` derives the modeled queue position instead of
assuming slot 246: sum the preceding Common block lengths in source order
and add the index in the filtered read list, then add the memory prefix.
The model follows the pin's [`Load0` operand allocation](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1539-L1548),
[`rval_asserts`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L840-L844),
and [`gen_all_assertions`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L771-L785).
The proof takes exact block lengths, ordered rows and the allocated operand
as inputs. The installed reader regression resolves the computed index in
the actual pre-block iteration and matches the root; reversing read order
fails that comparison. The proof does not identify the modeled splice with
an arbitrary upstream queue or reproduce Z3's fresh-name allocation.
The target
bounds, shape matches, and satisfaction of the named assertions remain
explicit. Neither theorem generates the assertions for arbitrary chains
or proves that a solver produces the supplied valuation.

## Replay and Lean checks

Run `tools/cerberus-bmc/capture-typed-profile.sh --projected OVERLAY NEW_OUTPUT_DIRECTORY` with the patched overlay. Use `--ordered` for the separate raw-order output. The runner first requires the legacy projected byte comparison. In ordered mode only, a mismatch enters a bounded semantic fallback that decodes both projected wires, joins the actual ordered Event/relation wire, and permits only the two fixed observed-address leaves at terms 163 and 166. Their field roles, `addr_pnvi` constructors, active-row attachments, nonnegative values and three-cell width remain checked. Changed result, unrelated integer, moved leaf and broken width controls reject. Default projected and all other modes have no fallback. `--projected-probes` also exercises reversed RF endpoints, extra/missing edges, retention of the initial action, a dropped co literal and a duplicated guard literal. Model-specific values such as addresses and clocks are not canonical; the fallback is limited to these two typed observed-address leaves and does not establish generic graph equivalence. The projected patch SHA-256 is `a231e44ea4855b27ffb1cd29b3a51ce418f88e00da0cf11fa268d3a9b7531652`; the ordered patch SHA-256 is `488fe00a7c50530994fea3d661fc96059b781c369ae35ea545831544d315c233`; the existing projected fixture SHA-256 is `dd86be8b7b408e5f5c2bb13c9dd595bd43860bc6dba17d9206c78b590d9127d7`, and the ordered fixture SHA-256 is `9d320084e79d0b76467b7ca0bd25659e55c5126e86230bce098dc8c50189c514`. The `dd86be8b` value is the committed `global-reader-branch-projected-v1.sexp` fixture, while `74befdd4` identifies a prior native replay sample with a different model-chosen address pair and is not a fixture replacement.

## Installed blocker against the typed footprint

[`Admission.BlockFootprint.check`](../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/Admission/BlockFootprint/Defs.lean) checks the positive-observation join for the existing writable-global receipt profile. It checks a supplied table, not its origin. In the regression, `Admission.check` produces that table from the selected receipt slice. From the supplied table, the blocker checker reads the two specified integers, the selectors for both reads, and active clocks. It checks all six guard bits against the typed candidate, including the omitted arm. Each Event ID is transported through the checked action-path certificate, not identified with a Lean row index. It then compares the actual conjunction's role/endpoint inventory with `GenericExtraction.footprint` by permutation and strictly evaluates the enumerator's own conjunction and negated blocker roots in that table (`true` and `false` respectively). The checker requires the portable iteration and graph joins; it does not rely on the stored result bit for either root.

[`BmcAdmission`](../../../tests/cerberus/BmcAdmission.lean) runs that join on the unchanged pinned captures. The Lean footprint retains initial co edges `(20,21)` and `(20,23)`. Its negative control changes only the omitted guard's value: the captured positive conjunction remains true, but the typed observation join rejects the change. The admitted table comes from the selected assertion slice, not a kernel replay of every solver assertion or a fresh Z3 query. The result is scoped to this checked join, not arbitrary upstream executions, complete enumeration, next-model coverage, or the later VC result.

Append `projected.sexp` after `enumerator.sexp` in `CheckSkeletonCorrespondence`. The Lean checker validates graph inventories, ordered term operands, projection and block structure, attaches the source table, and joins the return-expression, return-value and block roots to the enumerator receipt by structural comparison of typed ASTs. It checks the ordered location bits from PNVI address numerals and inclusive event maxima, checks RF/co bits using their retained selectors, clocks and location bits, and compares the full active `po`/`asw` and dependencies with the static carrier restricted to active endpoints. The observer additionally checks actual runtime AST identity, which the portable wire comparison does not imply. `BmcProjected` exercises malformed views and joins.

The primitive row-5 readout and the returned `specified_Int 23` are equal values in this sampled model. This review does **not** construct a shared admitted Lean valuation or establish that the installed return-binding and converter slice forces this result from row 5. Independent evaluation of all selected guard, setup, PNVI, write, RF, location and CAT slices under one decoded valuation, and a derivation through the original return expression and installed binding, remain separate. The conditional local theorem still has its explicit initialization and selected Raw schedule premises; this receipt does not discharge them.
