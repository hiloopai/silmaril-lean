# W2: all actual Core instantiation entries for the trap family

Continues [#10018 mapped-entry termination](wasm-v1-termination.md).
Opt-in API: `Silmaril.Wasm.V1.SOS.Instantiated.Thms`.

## Exact theorem and domain

For arbitrary host-function carrier H and nop prefix length n, let
`source n := (TrapStart.sourceModule n).toLime.toCore`.
The source module and both translations are the real existing ones, with no new
fixture. For **every** c admitted by the existing relation

```lean
Core.Instantiate .spec Reflection.targetHost ({} : Core.Store H) (source n) [] c
```

we prove

```lean
Core.behavioursOf .spec Reflection.targetHost c = {Behaviour.traps}
```

and independently exclude actual Core.Diverges from c. Here Reflection.targetHost
is explicitly noHost. There are no target execution/termination premises, no
excluded observation labels and no appeal to fuel. `exists_entry` proves an
admitted c exists for every n/H. This is a characterization of **all admitted
entries**, not only a theorem about a canonical bridge-selected witness.

## What the bridge actually relates

The general Lime1→Core instantiation bridge produces an actual Core.Instantiate
entry c and a real target path to the mapped result, with reached-store erasure
and ModuleInstSim. `prepare_core` first accounts for the segment programs, then
`start_sim` connects the Core module-index call to mapped invocation. These
interfaces do not generally assert raw equality between c and the mapped native
prepared entry. #9991's `Transport.core_instantiation` intentionally retained
those relations and actual execution, rather than claiming that equality.

In this concrete family there are no globals, tables, element initializers,
element segments or data segments. Inverting Instantiate.run forces EvalGlobals,
EvalExprs and EvalExprss to their nil constructors. All intermediate stores and
frames are consequently fixed. The actual `allocModule?` computes definitionally
to **exactly** the mapped prepared store and module. The void function type has
no recursive references to introduce a closure discrepancy; empty segment/global
fields have nothing for erasure to change. The saved allocated Wasm closure,
types, address-zero lookup, empty locals and outer module all agree here.

The concrete difference is **code**, not a state-identification assumption:

* actual Core Instantiate entry: `[plain (call 0)]`;
* mapped prepared entry: `[ref (func 0), callRefType actualDefinedType]`.

`entry` names the former using the mapped store/frame. It is not postulated to be
an instantiated configuration: `allocation`, `instantiate_inv`, `exists_entry`
and `instantiate_iff` prove that it is precisely the unique admitted one. The
existence proof reuses the actual predecessor bridge's Instantiate witness;
it does not assume target execution and discards that bridge's extra path facts.

Tests prove full entry equality would be **false**, by code lengths 1 versus 2,
while store and frame equality hold. This difference is reconciled by the actual
Core.call rule, not by silently rewriting the two entries equal.

## Exhaustiveness and reuse of the actual rank proof

`entry_step` constructs the real Core.Step from call 0 to the mapped entry.
`successor` uses the public call_vals_inv to characterize **every** actual first
Step: module lookup is 0 and actual store lookup fixes the Wasm function instance,
so the sole successor is the existing mapped entry. This is not just a forward
witness.

`finishes_iff` proves equality of the sets of finished final target states and
results from either entry. An actual finished path from the instantiated entry
cannot be reflexive, because call 0 is not any Core.Result.toAdmin. Its first Step
is therefore forced, and its suffix is a finished path from the mapped entry.
Conversely, prepend the genuine call Step to any mapped finished path.

`no_divergence` unfolds an arbitrary actual infinite Core trace, inverts its
forced first Step, and contradicts #10018's **well-founded residual rank** theorem
for the mapped entry. Finite success/finished uniqueness alone are not used to
exclude infinite traces. The finite-result proof from #10008 transfers via
finishes_iff; splitting the existing behavioursOf definition into its finite and
actual-divergence disjuncts proves singleton equality. instantiate_inv then
lifts the result to **all** actual Instantiate entries.

## Limits and preservation

This closes the mapped-entry versus actual instantiated-entry boundary on this
same noHost/empty-store/Profile.spec trap family, including every n. It is not
arbitrary-compatible-host erasure, general Core Instantiate determinism, broader
module-family reflection or unrestricted W2 completion. The raw equality that
fails is explicitly tested; no general cross-language raw-state equality or
equal cross-language primitive step counts are asserted.

No shared runtime/host/adapter/semantics/default exports, dependency locks,
regions or roots were changed. /work/repo remains untouched. Only opt-in new
modules and scope/acceptance documentation change.

## Checks

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.Instantiated.Tests Silmaril.Wasm.V1.SOS.Termination.Tests Silmaril.Wasm.V1.SOS.Reflection.Tests Silmaril.Wasm.V1.SOS.Transport.Tests Silmaril.Wasm.V1.SOS.CallerStart.Tests Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.Instantiated.Tests +Silmaril.Wasm.V1.SOS.Termination.Tests +Silmaril.Wasm.V1.SOS.Reflection.Tests +Silmaril.Wasm.V1.SOS.Transport.Tests +Silmaril.Wasm.V1.SOS.CallerStart.Tests +Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Zero/four-prefix actual admission and singleton-set equality; actual call
transition; false raw entry equality and exact store/frame equality; universal
admitted-entry equality/no-divergence; constructed actual finished trap path;
no divergence/value/exception observations; independently chosen predecessor
bridge entry covered by inversion. All nine predecessor test roots and their
native instantiation, host/success/failure/fuel/loop controls remain unchanged.
Twelve public API transitive axiom audits are restricted to propext,
Classical.choice and Quot.sound. Checks are focused, not a full local suite.
