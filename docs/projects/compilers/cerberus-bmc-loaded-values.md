# Cerberus BMC: evaluated integer `Loaded` payloads

[`LoadedValues.Defs`](../../../Silmaril/Cerberus/Bmc/LoadedValues/Defs.lean) generates `BaseWitness.ValueFacts` on a checked fragment of the pinned [`well_formed_rf`][rf] assertion at `rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. It composes with the [evaluated same-location checker](cerberus-bmc-same-loc.md). Neither step runs the solver or generates Core actions.

## Active payload representation

- [`TODO_LoadedSort`][sort] has distinct specified and unspecified constructors with fields of the object sort and `CtypeSort.mk_sort`, respectively. The active [`Loaded`][loaded] wraps integer scalars first in `base_loaded_int` and then in `loaded_ty_base`. Both operands of the supported equality have these same outer constructors. `Scalar` compares their entire inner tagged values: an integer in the specified case, an evaluated ctype tag in the unspecified case, and inequality between constructors. The caller's tag representation must preserve **and reflect** equality of evaluated `CtypeSort` values; it is not equality of unlowered C syntax or target layouts.
- [`Loaded.get_ith_in_loaded`][select] returns a base write itself at **every** index. For a specified `loaded_ty_array`, it selects from the raw `Int → base_sort` SMT array and wraps the result using `Loaded.mk_expr`. `Write.specifiedArray` accepts evaluated selections at signed integer indices, provided each queried result is a `base_loaded_int`. These are selections from the **flattened** array, not a C array interpreted by Lean. The [upstream flattening step][flatten] produces a specified raw array and adds separate assertions; the checker does not replay those assertions. The index is `read.span.base.index - write.span.base.index`, without dividing by the read size, clipping negatives, using span maxima, or imposing logical C bounds. An unconstrained cell requires the actual evaluated selection if queried; `none` means missing or unsupported, not a default value.
- The whole-write recognizer and indexed recognizer are separate. A specified array may select an unspecified integer, making only the latter true. An unspecified scalar makes both true. Whole-unspecified arrays are excluded: the active selector applies the **specified** accessor to the array wrapper, and the array obtained on the wrong constructor is not determined by the unspecified tag. Although the whole-write test would make the source disjunction true, this constructor does not fabricate its separate indexed flag or equality facts. Pointer values, noninteger reads, pointer/mixed array selections, and nonmatching/missing payloads are not in the typed fragment. Supply `none` when a required value cannot be projected. The commented alternatives are not used.

## Range and correspondence premises

Reads are restricted to `Ctype (_, Basic (Integer ity))`, exactly where the initializer calls [`assert_initial_range`][range]. For each such read, supply the evaluated `ImplFunctions.ivmin_map` and `ivmax_map` entries for that exact `ity`; the function emits the two inclusive inequalities. The upstream [implementation assertions][impl] define the bounds, but Lean does not reconstruct the type-to-bound maps or assume a particular ABI (including for `Bool` or `Char`). On a specified scalar, the specified accessor returns its integer field. On an unspecified scalar, `ReadPayload.unspecified` carries the actual evaluated result of the specified accessor from the **same valuation**. This is an explicit premise, not an interpretation of the tag, and a passing range test cannot make this read specified. `integerRange` is `some` for every supported read. Range only affects validity in the unspecified-write branch; the other branch is tagged equality without any range test.

Use matching event IDs/kinds, exact base indices, and evaluated payloads, tags, selections, accessor results and bounds from the same valuation. To compare the whole RF implication, use the same guard values, `rf_inv` choice and `same_loc` cell. `build` checks coverage for every read, write, and read/write pair (including inactive events and unchosen sources). It returns `none` if the snapshot is incomplete for that domain. The total `ValueFacts` API has placeholders outside that domain (for example, a nonread's range); they are not source facts, and a nonwrite cannot satisfy the active RF implication. The producer does not validate external valuation premises, type lowering, C memory layout, or solver satisfiability.

[`checkRead_iff` and `buildCandidate_checkRead_iff`](../../../Silmaril/Cerberus/Bmc/LoadedValues/Thms.lean) prove that the resulting witness check is equivalent to the evaluated RF implication on the covered fragment: a read guard implies a write source with matching location, the exact value branch and a true source guard. `buildCandidate` replaces only the value facts; successful construction does not mean the candidate is valid. Existing WitnessSmt, CAT, and Core generation are unchanged.

[Candidate regressions](../../../tests/cerberus/BmcLoadedValues.lean) compose location and payload construction and run the witness checker. They distinguish byte index `4` from scaled index `1`, exercise scalar and array unspecified branches, range gating, exact tag equality, and rejection of missing results.

```sh
lake build --no-cache --wfail +tests.cerberus.BmcLoadedValues +tests.cerberus.BmcSameLoc \
  +tests.cerberus.BmcBaseWitness +tests.cerberus.BmcConcreteRC11
bash scripts/check-layout.sh
```

[rf]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L895-L944
[sort]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L831-L921
[loaded]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L1215-L1290
[select]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L1330-L1358
[flatten]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4550-L4605
[range]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_common.ml#L533-L546
[impl]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_common.ml#L412-L503
