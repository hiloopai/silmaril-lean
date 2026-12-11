# Native selected import bindings: slots, addresses, and host tokens

Public API: `Silmaril.Wasm.V1.SOS.ImportBindings.Thms`.
This is a small **constructive** native slice extending the installed checked
family, not an exhaustive classification, rank, divergence or observer extension.

## What was already covered

The installed `ImportFamily` (#10127) accepts **any** `List (Fin N)` schedule.
Consequently an injection `Fin m → Fin N` followed by `List.map` already gives
sparse/reordered physical schedules such as `[3,0,3]` with unscheduled imports.
The old `valid`, `prepare_exact`, `native_history_reached`, `native_outcome_frame`
and native instantiation sufficiency already apply to that physical schedule.
Merely wrapping this embedding would not be new execution support.

`identity_prepared` formally identifies the new identity-binding example with
the OLD installed preparation for `[3,0,3]`. `same_physical_module` identifies the
rotated and identity modules. The low-level native execution rules are not
reproved: the new slice uses installed `CallNative.generic_host_return` and the
existing native call step, which already distinguish an address from a token.

## New distinction and domain

`Bindings m N` supplies:

1. an **injection** from logical selected binding indices `Fin m` to physical
   module import slots `Fin N`;
2. a **permutation** of the full table's native host tokens `Fin N`.

The full input store has N void hosts, but at physical slot/address j it stores
**`.host void (binding j)`**, not necessarily `.host void j`. All declared imports
are still the valid contiguous full table. Supplied addresses are STILL identity
`[0,...,N-1]`; the module instance's imported address map remains identity. This
is a host-token binding permutation, **not address remapping or aliasing**.

`token b i = b.binding (b.slot i)` is the actual native host token reached by a
logical selected call. `token_injective` and `filler_distinct` separate selected
bindings and filler tokens. A filler is outside the selected injection image,
not merely a selected binding absent from one particular schedule.

The family retains `N < 2^32`, checked call indices bounded by N, canonical
native numeric values/trap and input fields apart from host tokens, and the sole
defined void start **N**. N is the full imported table length, **not m and not
schedule length**. The native carrier is `Fin N`, including filler hosts, not
`Fin m`. Logical schedule entries may repeat; this is not address aliasing.

There are no gaps in the module-level import table. No arbitrary Wasm import
index, nonidentity module-to-address map, reordered supplied address table,
arbitrary host carrier/input layout/body, address aliasing or general Wasm claim.

## Genuine native preparation

The source module is exactly the installed `ImportFamily.sourceModule` on the
mapped physical schedule, so `valid` directly reuses installed validation.
`imports` proves real `ImportsMatch` against the **new actual input store**, not
the old canonical token=slot store. `allocate_exact` and `prepare_exact` prove
actual allocation and `prepare?` with all N host instances and the defined
function appended at address N. Preparation is not an assumed field.

`module_lookup` establishes checked module slot → supplied identity address.
`prepared_lookup` establishes address → **actual permuted host token**. These
are distinct lookup facts, rather than treating a module index as a host label.

## Constructive native histories

`History` reuses installed `Segment` with logical indices `Fin m` and exact
native stores over `Fin N`. Its returned edge is the actual native outcome

```
host (token b i) s [] (.returned t r)
```

so no returned-adequacy axiom or assumed execution is inserted. `Lookup` names
that actual host token at the scheduled address, at every positive successful
history. `LookupAfter` asks for the precise next lookup only after a successful
**nonfinal** reply; `lookup_of_after` obtains initial lookup from real preparation.
It is not merely WF or a function-type frontier, and it imposes no final lookup.

* `initial_body` is actual native defined-function invocation at full-table N.
* `call_step` invokes the address for the physical slot, not the host token.
* `pending_return` uses the actual bound host token and its native returned
  outcome. Exact t is retained and returned values append in order.
* `history_reached` and `pending_reached` construct actual native `Steps` to
  every supplied successful history endpoint, with its **whole native store**.
* `history_frame` reaches the actual outer result frame, including raw nonempty
  words. This is not a claim of a supported void result or successful
  instantiation for those raw words.
* `instantiate_values` completes an empty-valued history through actual native
  frame exit and genuine `Instantiation`.

`runtime_lookup` separately proves that actual native append callbacks preserve
the necessary function bindings. `empty_prefix_history` reuses the installed
pure `empty_segment` lemma; `empty_prefix_reached` and `empty_instantiation`
then prove actual execution. Their fold computes **only native store updates**,
not an evaluator, assumed run, fuel or termination field.

Successful returned segments and empty-return instantiations are the scope of
this slice. No new trap classification, arbitrary-Step necessity, exhaustive
finite iff, D/no-D, rank, no-response, unsupported-result exclusion or observer
statement is inferred from these constructive witnesses.

## Inhabited sparse reordered comparison

The same full table has **N4**, selected count **m2**, logical schedule `[0,1,0]`
and physical schedule **`[3,0,3]`** (length3). The full token permutation is:

| Physical slot / supplied address | Rotated native token | Identity native token |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 (filler) | 2 | 1 |
| 2 (filler) | 3 | 2 |
| 3 | 0 | 3 |
| 4 | defined start | defined start |

Both use the **same module, supplied addresses and native host semantics**.
The actual input stores differ (`input_not_identity`): slot/address3 contains
host0 in the rotated store, host3 in the old identity store.

All compared endpoints follow actual native rules:

| Profile | Actual selected tokens | Exact raw returned values | Exact appended globals |
|---|---|---|---|
| rotated | `[0,1,0]` | `[0,101,2]` | `[10,11,10]` |
| identity | `[3,0,3]` | `[300,1,302]` | `[13,10,13]` |

`middle_pending`, `middle_lookup` and `middle_return` show the actual noninitial
pending slot0, bound host1, actual first native store and next reply101 in the
rotated case. `word_history` / `word_frame` give the complete raw history and
outer frame for BOTH runs. `success` separately gives actual empty-return
instantiations at their exact third stores. Host callbacks append fresh mutable
numeric globals `10+actualToken.val`, **not `global.set`, module-global mutation
or arbitrary overwrite**. All other store fields remain those of the prepared
store; `exact_stores` also checks preservation of the entire function table.

The two filler host instances really occur in genuine preparation; neither is
a selected token. Start4 differs from selected count2 AND schedule length3.
An additional all-filler m0/N1 empty-schedule test keeps these metadata distinct.

## Verification and boundaries

```sh
lake build --wfail +Silmaril.Wasm.V1.SOS.ImportBindings.Tests
```

The new root runs alongside all33 retained native/W2 roots. All36 wrapped
exports and inline checked bound are axiom-audited: only `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`, new axiom or `native_decide`.
Exact-head CI, fresh single-attempt merge clearance and independent actual-merge
replay evidence belong to the PR receipt. Dependency/unaffected caches may be
reused; this is not a from-scratch runtime rebuild.

All files are new-topic additions. No predecessor/shared API/docs,
runtime/semantics/host/adapter/ToCore/default-root/lock/region files change.
Python/overall acceptance and the installed rank/observer scope are unchanged.
