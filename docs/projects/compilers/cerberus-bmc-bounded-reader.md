# Bounded replay for the writable global reader

[Chain.check](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Defs.lean)
selects a nullary typed procedure with any admitted right spine of discarded,
ordinary signed-int stores to one writable global. Let `k` count these stores.
The suffix compares a load from that global with a literal, executes one of
two assignments, then reloads and transfers the result via a saved label.
The starting point is the selected key in the projected file. Resolving a
CLI name, typechecking an arbitrary file and C startup are outside this API.

## Depth and registration

The [capture](../../../tools/cerberus-bmc/capture-typed-profile.sh#L413-L420)
sets `D = 3`. At Cerberus [b3e11ea](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a)
the [configuration][config] gives run depth D and Core call depth max(D,10).
The [table][table] starts empty, counts active expansions per name, and
restores the prior count on return. The [root][root] visits globals and the
selected body without an implicit call. Siblings reuse the parent counts.

| Pin | Where the count matters |
| --- | --- |
| [Erun][run] | Test the old label count before lookup. Counts 0 through 2 pass. Substitute the actuals, push for the continuation, restore and register under the run UID. |
| [Esave and Ebound][save] | No charge. Save visits the defaults-substituted body. Bound visits its child. |
| [PEcall][call] | Inline actuals before looking up depth and the library declaration. Count 9 permits one more expansion, 10 cuts. Push for the substituted body only, restore, then register. |
| [Eccall][ccall] and [Eproc][proc] | Use D and max(D,10) respectively. Both are excluded. [PEimpl constants][impl] have their own expansion without this push and are excluded too. |

[Depth](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Depth/Defs.lean)
represents this table by active names, distinguishing symbols from implementation
names. The cutoff case rejects admission. The pin instead installs an error
expansion, so rejection says nothing about SAT. The pure checker classifies
depth before attempting library expansion. On admitted calls the existing
inliner checks atomic actuals, for which argument traversal has no nested
charge. Failure precedence for malformed calls is outside the result.
Spine fuel, the 128-based erasure budget, traversal fuel `n+6+k`, substitution
fuel and initializer execution fuel are independent of these counters.

## Checked implications

1. Given a selected chain and successful terminal inspection,
   [register_iff and registered](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Thms.lean)
   derive the exact run cutoff and both substitutions. They prove full-owner
   typed resolution, the singleton erased save, and the nearest-frame jump
   for any already evaluated singleton argument and fallback. The
   [typed search][search] skips unsequenced operands while Raw `saves`
   scans them. Inspection excludes hidden transfers there and in inactive
   branches. At suffix root `r`, run and save occur at `r ++ [0,1,0,1]`
   and `r ++ [1]`. Their virtual children are pure. Only the former carries
   the label count 1, including when a pure callee shares that key.
2. [Calls.admit](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Calls/Defs.lean)
   checks the initializer’s conversion operand separately and scans every
   expanded reader visit, including both arms. Recursive calls use
   `Taint.Inline.expand` with the projected file, supplied runtime and
   occurrence-based binder names. [covered, call_step and permissions](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Calls/Thms.lean)
   give ordered per-visit batches, descent into the actual expansion, and
   matching `Occurrence.supplies` results at every recorded reader call.
   Use the log for the same owner and expressions. Path permissions do not
   authenticate an arbitrary replacement expression. The scan uses the
   action-cache schedule and records pure calls after their descendants.
   It does not reconstruct the pin’s interleaved fresh-ID allocation.
3. [Replay.exact_replay](../../../Silmaril/Compiler/Core/Verified/GlobalBranch/Prefixed/Chain/Bounded/Replay/Thms.lean)
   takes structural checks on six cuts, successful cache derivation, evaluation
   and order resolution. It proves success of `Producer.walkDerivedCache`.
   For either checked condition b, all k prefix actions are active, followed
   by `[(g,true),(l,b),(r,!b),(t,true)]` for the comparison load, yes store,
   no store and result load. The [raw order][order] is the ordered prefix
   product followed by `[(r,t),(l,t),(g,t),(g,r),(g,l)]`. There is no
   cross-arm edge. [Both arms][actions] survive before filtering.
   `stable_visits` and `writes` fix the entire postorder cache UID sequence
   independently of b. The checked typed and erased scans retain polarities
   and ordinary load/store kinds. The local UID is `pathCode`, the local
   leaf ID is `pathCode + 1`. Neither is an observed pin ID or a ranked ID.
4. `Replay.at_entry` uses a separate `Initializer.SlotRun` certificate for
   the actual Create and Store, and the replay checks at the entry decision.
   It executes k Core stores under the enclosing return frame, preserves
   the allocated slot identity and derives the signed site value from the
   last payload or initializer. Thus b is equality to the checked literal.
   This step ends before the guard load. No external input chooses b.

## Remaining bridge

The next correspondence must identify actual post-substitution and SSA
registrations, guard and drop terms, and leaf emissions in one upstream
invocation. It needs agreement of the pin’s name comparison with Core keys,
freshness of the binder namespace, and the prepared library bodies. A matching
runtime commit field alone does not certify those bodies. The two global
rows are outside the k+4 reader list. Prove the renaming including Create
and the initializer, then transport through [mk_preexec][preexec] and its
thread and dependency filters. The [existing receipt](cerberus-bmc-chain-receipt.md)
covers the empty prefix only. Synthetic longer spines supply no new receipt.

No RF edge is inferred from raw order. For behavioral coverage one still
needs both active load values and latest same-slot write origins in a
completed, independently defined Core execution, including arena scheduling,
and a matching model for every eligible execution. Neither direction for
the installed queue, native solver behavior, nor general termination follows.

## Focused checks

```sh
lake build --wfail +Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Audits
lake env lean -DwarningAsError=true -DautoImplicit=false tests/cerberus/BmcBoundedReader.lean
```

[config]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_globals.ml#L81-L101
[table]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L66-L107
[root]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L649-L665
[run]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L599-L632
[save]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L586-L598
[call]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L274-L314
[ccall]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L456-L521
[proc]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L524-L560
[impl]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L193-L208
[search]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/frontend/model/core_aux.lem#L1681-L1750
[actions]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4882-L4944
[order]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5012-L5065
[preexec]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5418-L5524
