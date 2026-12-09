# Native injective supplied addresses

API: `Silmaril.Wasm.V1.SOS.ImportAddresses.Thms` (47 wrapped theorems).
This is a constructive native admission/execution slice, extending the
[slot-to-host binding slice](wasm-v1-import-bindings.md) without predecessor edits.

## Existing API investigation and reuse

A search of public V1/execution APIs and the wider Wasm address/renaming APIs
found **no applicable native preparation/address-equivariance theorem**.
`Equiv/Function.lean` relates invocation behaviours inside a fixed store; global
and exception renamings concern different address sorts/profiles. None supplies
this native allocation into a larger preexisting function store. No general
address-equivariance theorem or transport assumption is introduced here.

Installed `CallNative.generic_call_step` and `generic_host_return` ALREADY take
independent module index, function address and host token. They are reused,
not reproved. Installed checked module validation and pure `empty_segment` are
also reused. The new work is genuine supplied-address admission/allocation,
actual module-instance lookup, and constructive native execution in that context.

## One mapping interface and precise domain

`Layout m n l` gives:

* an injective selected logical map `Fin m → Fin n`;
* an injective supplied location map `Fin n → Fin l`;
* a permutation of all `Fin l` actual native host tokens.

The full **module import table remains contiguous**, length n, and its checked
void body calls mapped selected module indices. Source n satisfies `n < 2^32`.
The preexisting input has l void host instances, canonical fields apart from
the token permutation. Its native carrier is `Fin l`. Supplied addresses are
`address (location slot)`, in module declaration order, not necessarily identity
or contiguous in the store. No aliases: both maps are injective, and actual
host tokens are distinct through the permutation. Repeated scheduled calls are
not aliasing.

The native function-address carrier uses natural addresses. `allocated_length`
proves extent l+1; `allocated_count_bound` separately gives l+1≤2^32 when the
preexisting extent l satisfies that bound. The concrete extent6 satisfies it.
No arbitrary input layout, arbitrary Wasm body or arbitrary host carrier is
claimed.

## Start INDEX n versus fresh ADDRESS l

`sourceModule` is exactly the installed checked n-import module on the mapped
physical schedule. Its defined start **INDEX is n**, independent of selected
count and schedule length. The actual allocated native module instance is

```
funcs = supplied function addresses ++ [fresh address l]
```

Its function map has length n+1, while the physical allocated store has length
l+1. `input_length`, `imported_exact`, `allocate_exact` and `prepare_exact` prove
these facts from genuine native operations. `imports` proves real `ImportsMatch`
against the actual input; preparation is not an assumed field.

`start_index_lookup` proves module index n resolves to **address l**.
`start_address_lookup` proves the actual allocated store contains the defined
Wasm function **at l**, after the entire preexisting extent. `fresh_not_imported`
proves every imported supplied address is strictly below l. Native `prepare?`
therefore yields initial `.invoke l`, not `.invoke n` in general.

`module_lookup` separately proves checked module slot→supplied address;
`prepared_lookup` proves actual address→native host token. Neither is replaced
by a function-type frontier or a token relabeling.

## Actual constructive execution and exact native stores

The new frame uses the actual nonidentity module instance. `initial_body`
executes the allocated start at address l. `call_step` and `pending_return`
instantiate the installed generic native rules with the exact supplied address
and separately bound token.

`History` reuses `Segment` on logical selected indices, with actual native
returned edges `host (token a i) s [] (.returned t r)` and whole native stores.
`Lookup` requires the actual unresolved head address/token at positive successful
histories. It asks nothing after a completed history; no final lookup is needed.
`history_reached`, `pending_reached`, and `history_frame` prove actual native
Steps to those exact endpoints. `instantiate_values` exits the actual void
frame and packages genuine native `Instantiation` for completed empty values.

`runtime_funcs` / `runtime_lookup` prove lookup for the actual append-callback
model. The store-update fold in `empty_prefix_history` / `empty_instantiation`
computes only native store updates; its execution is proved by native Steps.
It is not an evaluator, fuel, termination field or assumed run.

Raw word histories only reach an actual outer frame. They are **not** claimed
supported void instantiations. No exhaustive finite classification, arbitrary
Step necessity, trap, D/noD, rank, Core, adapter or observer extension follows
from these constructive statements.

## Inhabited nonidentity example

Logical count m2, full module imports n4, preexisting extent l6, logical schedule
`[0,1,0]`, checked physical module schedule `[3,0,3]` (length3):

| Module slot | Actual supplied address | Actual token (rotation +2 mod6) |
|---:|---:|---:|
| 0 | 4 | 0 |
| 1 | 1 | 3 |
| 2 | 5 | 1 |
| 3 | 2 | 4 |
| 4 (defined start) | **6 (fresh)** | Wasm function, not a host |

Actual selected addresses are **`[2,4,2]`**, tokens **`[4,0,4]`**. In particular,
first slot3, address2 and token4 are three different numbers. The actual native
pending instruction invokes **address2**, and the actual returned rule calls
**host4**, returning400 and appending global14. A reached noninitial pending
address4 calls host0, returns1 and appends10. The final host4 returns402 and
appends14.

The whole exact third store is the target of actual native raw-frame execution
`[400,1,402]` and, in the separate empty-reply profile, actual supported
Instantiation returning `[]`. Its globals are `[14,10,14]`; function table and
other non-global fields remain those of the genuinely prepared store.
These are fresh host-global appends `10+actualToken.val`, not `global.set`,
module-global mutation or arbitrary overwrite.

**Preexisting addresses0 and3 are outside the ENTIRE supplied image**, not
merely unscheduled imports. They contain unrelated host tokens2 and5, remain
present after allocation and all model replies, and are tested explicitly.
The module start index4 is NOT its address: the actual preexisting store entry
at address4 is still **host0**. The defined start really resides at **address6**.
This cannot be explained merely by renaming host tokens in #10138's identity
supplied-address table.

An additional m0/n0/l1 test shows an empty imported table with defined start
INDEX0 still allocating actual start ADDRESS1 after an unused preexisting host.

## Exact identity specialization

`ofBindings` specializes the SAME Layout interface to l=n and identity supplied
locations, using #10138's selected map and token permutation. Public identities
cover input, supplied table, checked module, prepared record, native body,
pending configuration, successful history, and actual lookup. No parallel
identity execution classifier is maintained or reproved.

## Checks and boundaries

```sh
lake build --wfail +Silmaril.Wasm.V1.SOS.ImportAddresses.Tests
```

New root plus all34 retained native/W2 roots. All47 exports have transitive
axiom audits allowing only `propext`, `Classical.choice`, `Quot.sound`; no
`sorry`, new axiom or `native_decide`. Exact-head gates, fresh per-PR single
attempt clearance and independent actual-merge replay are recorded in the
receipt. Dependency/unaffected caches may be reused, not a from-scratch runtime
rebuild.

Only new-topic files and this new doc. No predecessor/shared API/docs,
runtime/semantics/host/adapter/ToCore/default-root/lock/region edits. No address
aliasing, general address-equivariance, arbitrary Wasm indices/body/carrier,
exhaustive/Core/rank/D/observer or Python/overall acceptance extension.
