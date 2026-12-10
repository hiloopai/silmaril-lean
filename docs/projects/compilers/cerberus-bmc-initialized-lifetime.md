# Cerberus BMC: initialized global load / Kill provenance bridge

[`InitializedLifetime.checkPair_iff_eval`](../../../Silmaril/Cerberus/Bmc/InitializedLifetime/Thms.lean) checks one evaluated pair of the pinned [`memop_vcs`][vcs] lifetime assertions. The head is the ordinary load admitted by [`BodyRead.Prepared`](../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/BodyRead/Defs.lean); the other event is a supplied Kill. The theorem reuses the [actual typed load operand evaluation](../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/BodyRead/Thms.lean) after matching the weak binder for the initialized global. For the supplied Kill symbol, it reads the same runtime binding as `evalUpdate`, accepting only the allocated-object constructor. This does not run either memory effect.

## Source boundary

In the pinned PNVI sort, [provenance is a pointer field][ptr]. For a load and Kill, [`provs_of_bmcaction` and `compare_provs`][provs] compare two singleton provenance lists. Their intersection is nonempty exactly when those integer fields agree. The numeric addresses can differ; equal numeric addresses with different provenance do not intersect. This is not `SameLoc`, full pointer equality, or a lookup in the live allocation table.

Supply the Kill's symbol and its evaluated environment, plus its action ID, both guards and **forward** `hb(load, kill)` from the same evaluated instance. The load ID comes from the admitted body load. For source correspondence, the caller must identify that load in `exec.actions` and the supplied Kill in the initializer's `kills` list, use unique source action IDs (so ID equality represents event equality), and match the two evaluated allocated-pointer projections to their upstream pointer fields. The checker does not create a Kill, discover membership in the upstream event carrier, determine guards, or compute happens-before. An equal-ID input exercises the source exclusion; it does not admit a load and Kill with duplicate source IDs.

The result is `none` when the symbol is absent or does not evaluate to a supported allocated pointer. Otherwise the VC passes exactly when an active, distinct load/Kill pair with no forward `hb` has **different** provenance. The check is a single positive VC, not a whole-execution judgment. The [`PtrValidForDeref` result binding][deref] uses a related predicate with a different head filter and assertion role; that binding, other memops, free-of-static-allocation VCs, allocator/lifetime correctness, and installed-Cerberus parity are outside this slice.

For a separate, reproducible upstream observation of one installed Load/Kill VC, see the [pinned lifetime capture](cerberus-bmc-lifetime-capture.md). The observed procedure is not itself admitted by `BodyRead.prepare`.

## Candidate inventory

[`Carrier.mem_candidates` and `Carrier.checkLoadPair_eq_some_iff`](../../../Silmaril/Cerberus/Bmc/InitializedLifetime/Carrier/Thms.lean) attach the same checker to actual finite `Preexec` vertices with supplied `ConcreteRC11.Event` roles. Ordinary loads, stores, RMWs, Kills, pointer diffs and pointer array shifts are heads. Kills in **either** partition are tails. `PtrValidForDeref` and fences are not heads; self-pairs and inactive pairs are kept in the inventory. The ordered product uses the pinned [Cartesian helper][product]'s reverse traversal. Guards are read from `Preexec.activeB`, and the checker consumes the forward matrix entry `hb a k` without a visibility restriction. The adapter accepts only the admitted load's ID and ordinary NA-load role on the head; the existing evaluator theorem supplies the supported operand equations.

`ConcreteRC11.Form` retains `kill` but collapses Memop subtypes, and `Preexec.Action.label` is not role evidence. The interface therefore requires unique IDs and exact source form/subtype correspondence on the full carrier. The existing [`BodyRead.carrier`](../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/BodyRead/Thms.lean) has only create/store/load. A nonempty upstream instance still needs a role-preserving Kill row in `initial_actions ++ actions` and a theorem tying that row's operand and environment to the supplied evaluator inputs. An allocated symbol lookup alone provides neither. The extended test inventory supplies these rows explicitly; it is not a Kill-lowering theorem.

## Generated symbol Kill

[`GeneratedKill.check`](../../../Silmaril/Cerberus/Bmc/InitializedLifetime/GeneratedKill/Defs.lean) uses a dedicated scoped Core producer rather than supplied Kill rows. Only this producer opts into symbol-Kill lowering. Default `CoreAdapter.supportedAction` and `CoreActionMetadata.classify` remain load/store/fence-only; the ordinary scoped, direct-scalar, initialized-reader and [effectful](cerberus-bmc-effectful-bool-spine.md) boundaries do not gain Kill support. A typed `Kill(kind, symbol)` contributes an ordinary row with its occurrence ID and polarity; the adapter resolves the operand by that row's path, checks the classification, and reuses the lifetime checker. This follows the pinned [Core-to-IKill][ikill], [Kill emission][emit-kill] and [symbol taint][kill-taint] boundaries. The [typed evaluator theorem](../../../Silmaril/Cerberus/Bmc/InitializedLifetime/GeneratedKill/Thms.lean) connects a returned Boolean (including `false`) to the evaluated allocated pointer for that very symbol. The producer now admits the prepared reader’s exact named weak pointer bind in the same body as the Kill. It reuses `BodyRead.loadBody`, checks exact reconstructed syntax (not just key equality or read role), and rejects a Boolean scope binding for the global source key. Neither the bind nor the load is rewritten for lowering. A returned check identifies the load row as the right child of that reader node and the Kill as a member of the same candidate inventory. `checkAt_common_pair` reuses `BodyRead.actual_load` for the global source lookup, actual pattern match, and load operand under the extended environment. The default `ScopedBody` path still rejects named weak sequences.

The occurrence ID allocation, Kill’s lexical environment and forward HB matrix remain inputs. The checked regression has one generated load/Kill carrier, but it is not a receipt from an installed upstream run. No execution of Kill, common solver valuation, or end-to-end parity is claimed.

The existing [typed global-load regression](../../../tests/cerberus/BmcGlobalScalarInit.lean) exercises differing-address/same-provenance and equal-address/different-provenance pairs, each guard, forward `hb`, equal-ID exclusion and unsupported operand lookups. The carrier regression checks partition asymmetry, Memop subtypes, inactive and self-pairs, and rejection when only reverse `hb` holds. No reader guard, result extraction, or SMT lane is changed.

```sh
lake build --no-cache --wfail +tests.cerberus.BmcGlobalScalarInit
bash scripts/check-layout.sh
```

## Conditional producer equations for the installed pair

The [same-run identity check](cerberus-bmc-lifetime-join.md) ties annotations 219 and 209 to
Load 5 and Kill 4 and their actual ASTs. [`Translated.emittedPair`](../../../Silmaril/Cerberus/Bmc/InitializedLifetime/Translated/Thms.lean)
uses one valuation of the following translated `BindLet` shapes:

```text
_486_502!79 = ptr_pnvi(2, base_addr_2!94)  -- local create / Kill operand
_493_495!72 = ptr_pnvi(1, base_addr_1!93)  -- global create bind
?_483!71    = _493_495!72                 -- installed global alias
_490_509!86 = ?_483!71                    -- weak bind / Load operand
```

`Producers.operands` transports both full pointer fields, including the separately
interpreted address indices. `Producers.pair_of_distinct` takes distinct allocation IDs,
not an assumed inequality of the read-out pointers' provenances. The pinned specialization
uses IDs 1 and 2 to derive the inequality and prove `InitializedLifetime.pair` true.
It reads the two guards and forward `hb(5,4)` from the same valuation, but disjoint
provenance suffices for any values of those cells. No separation of numeric addresses
is needed. The [regression](../../../tests/cerberus/BmcLifetimeTranslated.lean) rejects a wrong
local create base and a wrong global alias, even though the endpoint values are unchanged.

This is conditional on satisfaction of **all four** equations in that valuation. The pinned
binding dump shows the shapes; the installed identity receipt does not certify those binding
roots. This theorem does not check the solver queue, authenticate a model, change the observer,
or identify the checkpoint valuation with a later enumerator or restored model.

### Separate Core allocation premise

[#9064's typed cut](cerberus-bmc-lifetime-typed.md) finds the actual local create binder reused
by the Store and Kill and applies `loadBody_iff` at the original weak-bind subtree. Its lexical
theorem proves both lookups **given** the actual create pointer and the reader's global
binding. It does not produce those pointers, execute the source prefix or prove `Prepared`.

For a later source correspondence, the minimal provenance-only interface consists of:

1. The actual global installation and local create producing allocated Core pointers, with
   distinct Core allocation identities, and the corresponding lexical lookup premises.
2. An origin map from those Core identities to translated allocation IDs, injective **on
   those two origins**, with equations mapping the global origin to 1 and the local origin to 2.

This transports provenance disequality without identifying a Raw address with an SMT
base index. Full pointer correspondence would additionally require a justified address
relation. Neither interface is inferred from the readouts or manufactured by filling a Core
environment from the model.

```sh
lake build --no-cache --wfail +tests.cerberus.BmcLifetimeTranslated
```

[provs]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L106-L134
[ptr]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L566-L616
[vcs]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1042-L1061
[deref]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1018-L1039
[product]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_utils.ml#L242-L246
[ikill]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1518-L1527
[emit-kill]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4763-L4769
[kill-taint]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5225-L5239
