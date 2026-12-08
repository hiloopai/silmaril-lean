# W2: a genuine store-changing caller host reply

Opt-in API: `Silmaril.Wasm.V1.SOS.HostMutation.Thms`.
Builds on [CallerTransport](wasm-v1-caller-transport.md) (#10056), using the
actual [CallerStart](wasm-v1-caller-start.md) (#9979) changed-global control.
The subsequent opt-in [exact-policy target classification](wasm-v1-mutation-classification.md)
closes this development's missing all-target finite-state/projection and divergence
classification. The bounded results and limitations below describe this original
HostMutation API, not a limitation of that later exact-policy theorem.

## Exact mutation, not a preservation assumption

The source is exactly CallerStart.sourceModule: void imported host at index 0,
allocated void defined start at index 1, body `[call 0]`. Carrier Unit,
Profile.spec, original one-host input store, positional import `[func 0]`.
Preparation, validation, bounds and actual Instantiate admission are the real
predecessor results, not fabricated prepared configurations. The host receives
**the allocated two-function store**, not the original one-host store.

The original #9979 control replaces that store's empty globals list by
`[⟨i32 9, var⟩]`, preserving its functions and other fields. We use exactly this
operation. On the actual reached store it **adds a fresh mutable numeric global**;
it is not a global.set instruction, not a write to an existing imported global,
and not a module-defined global initializer. The unchanged real module has no
global addresses and does not itself read this host-allocated global. The
nontrivial effect is observed in the reached store.

`allocated_wf` proves the actual post-allocation Lime1 StoreWF: the defined
closure's saved function addresses 0 and 1 are allocated; memories are empty.
`wf` proves this mutation preserves StoreWF for any well-formed Lime1 store,
because functions and memories are unchanged. `frontier` proves StoreExt
reflexively on the identical function list. `mutated_wf` and `actual_frontier`
instantiate both obligations at the **actual mutation** without asking for
well-formedness/extension as hypotheses. `global_typed` separately constructs
Core ValOk of the concrete numeric value against its declared global type,
in any store; the global is mutable. This matters because the existing adapter's
StoreWF checks function reachability/memory bounds, not general global typing.

## Both genuine adapter contracts

Native/Lime1 runtimeHost A D permits exactly:

* empty-argument return of `trap` at `change s`, if independent proposition A;
* explicit divergence on empty arguments, if independent proposition D.

Core coreHost A D permits exactly the corresponding concrete Core store update
and trap, or D divergence. Both policies are defined at arbitrary reached stores,
not only the initial store. `native_return_iff` and `core_return_iff` state their
pointwise **exact** outcome adequacy. A is not an evaluator or assumed run.

`lime_compatible` discharges the actual V1-to-Lime1 code-mapping contract.
`core_compatible` discharges the actual Lime1 HostCompatible, including the
above preservation/frontier proof and an outcome match at **every erased-related
Core store**. For returns it chooses the real Core store with its globals field
updated, not the old input store or a postulated matching store.

No adapter obstruction exists for this control. The concrete mutation commutes
with both code mapping and store translation. Core Store.erase normalizes global
declared numeric types from their current values; the chosen global's declared
and actual numeric types already agree. `erase_change` and `change_square`
prove the relevant equations. InstantiationBounds.noGlobals restricts the
**module's defined initializer globals**, not globals added by a host reply;
that genuine module bound remains discharged. We do not infer that arbitrary
initializers, global retyping or arbitrary host mutations transport.

## Actual Core admission, result and exact reached projection

`transported` starts with the genuine native Instantiation returning at `after`
and invokes **both actual instantiation adapters**. It produces actual Core
Instantiate, Steps and terminal trap code, with exact promised relation:

```lean
ToCore.Store.erase d.store = (after.mapCode V1.Func.toLime).toCore
```

`public_result` additionally exposes `Behaviour.traps ∈ behavioursOf ... c` and
these **actual**, not erased, reached-store projections:

```lean
projection d.store = [(Mutability.var, global.value.toCore)]
d.store.funcs.length = 2
```

Here projection is the list of global `(mutability, value)` pairs. Erasure
preserves this projection; `projection_erase` proves it rather than assuming
raw-store equality. `mutation_nontrivial` shows any store with this projection
differs from the actual allocated pre-host Core store, whose globals are empty.
The tests combine this inequality with the genuine adapter-produced result.
The projection deliberately does not claim to recover erased declared global
types, segment metadata or an arbitrary raw final store from adapter equality.

## Bounded native reflection and controls

`native_iff` says the genuine native trap Instantiation at the exact native
after-store/module exists iff A. `finite_requires_reply` proves that **any actual
finite target result** at the canonical entry implies A: if A is false, the
exact Core host equals #10056's no-return policy, whose all-path finite-result
classification excludes every finite result even when D is true. This uses
pointwise target adequacy, not a converse of forward host compatibility.

`native_reflection` proves existence of an actual Core trap result iff that
native trap Instantiation. `instantiated_native_reflection` applies it to
**every actually admitted Core entry**, without assuming a target execution or
termination. The forward witness includes the reached-store relation above.
This is trap-result-existence reflection at the fixed after-store, NOT a claim
that an arbitrary final target store equals after, nor an exhaustive observation
set/termination theorem when replies are enabled. In particular, the exact
reached-store projection is asserted for the genuine bridge-produced witness;
all mutable-target final-state uniqueness is not proved here.

`transported_divergence` exercises the genuine native/Lime1/Core divergent
instantiation bridges. `divergence_self_step` exhibits the real parked-host
self-step even when the changing return also exists. With A false,
`no_reply_behaviours` classifies **all admitted-entry observations** exactly as
D divergence; A=false/D=false still admits the module, blocks at the parked
host and has an empty observation set, not trap/divergence. The destructive
empty-store reply remains incompatible with **every** target host; its control
now uses the actual allocated two-function store and proved allocated_wf.
All earlier raw-nonvoid blocking, direct-host contrast, success/trap/loop/fuel
controls are rechecked through the predecessor roots.

## Scope and reproduction

No shared runtime/adapter/semantics/host/default/root/region/dependency edit,
no other topic's Proofs/Raw import, no synthetic comparison runner. Only new
opt-in topic modules and acceptance/scope documentation. `/work/repo` untouched.
Arbitrary mutable-host observation classification, overwrite of an existing
global, general store extensions, broader bodies and unrestricted W2 remain open.
The existing noGlobals module-initializer restriction has not been weakened.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.HostMutation.Tests
```

Focused warning-fatal and make check roots are HostMutation plus all thirteen
predecessors: CallerTransport, HostTransport, Success, Instantiated, Termination,
Reflection, Transport, CallerStart, HostStart, TrapStart, FamilyInversion,
NopFamily and NoStart (each `.Tests`, with `+` prefixes in CHECK_TARGETS).
Twenty-seven public API transitive axiom audits allow only propext,
Classical.choice and Quot.sound. These are focused local checks, not a full
local repository make check. CI checks its applicable exact-head gates, and
installation is independently replayed from the actual merged revision with
affected artifacts removed; dependency artifacts may be reused.
