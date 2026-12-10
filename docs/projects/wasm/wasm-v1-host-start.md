# Native V1: actual imported host starts

Continuation of [trap starts](wasm-v1-trap-start.md). Opt-in API:
[HostStart/Thms](../../../Silmaril/Wasm/V1/SOS/HostStart/Thms.lean).

## Native validation, imports and preparation

The smallest real route exists without a shared-definition change: one void
`[] → []` function type, one function import `env.start` of that type, start
index zero, **no defined functions**. Native ModuleValid is proved. Start validity
looks up the imported function in the actual validation context.

Native ImportsMatch consumes an already resolved positional list of ExternVal;
it does not resolve names through an environment. `imports_iff` fixes the import
to supplied address `a`, a real store lookup, and exactly the void function type.
The correspondence theorems specialize that lookup to an actual `.host` instance;
matching an imported Wasm function is possible natively but is outside this API.
Neither a function instance nor a prepared witness is fabricated by a premise.

`allocation_exact` and `prepare_exact` reduce actual native allocation and
preparation. With `[func a]` allocation returns the **unchanged entire store**
and instance `{types=[void], funcs=[a]}`, with all other instance fields empty.
There are no fresh definitions or segments: every store region/frontier is
unchanged, rather than advanced. Real prepared start is `[invoke a]` with the
module's empty-local frame. Theorems hold for arbitrary raw stores/addresses;
execution correspondence additionally requires the actual typed host lookup.

Import matching is a **separate native Instantiation premise**. `prepare?` does
not check import kind, type, store lookup, or list arity itself. Thus an
out-of-bounds supplied function address can prepare structurally but is rejected
by ImportsMatch and cannot instantiate. With no supplied imports the native
start lookup itself fails (`prepare? = none`). Tests separately reject wrong
kind, wrong type, missing imports and out-of-bounds lookup. This is not a new
runtime import validator, and these structured inputs do not assert parsing.

## Existing host contract and exact correspondence

The inspected shared `Execution.Host` interface is a relation
`H → Store → List Value → HostOutcome → Prop`, not a total deterministic function.
The runtime outcome is `returned after r | diverged`; `r` includes trap.
Generic Host.Preserves and Host.Compatible impose explicit optional invariant,
store-relation and simulation assumptions. They are **not** implicit premises
of native V1 Step or Instantiation. Native callout location/Answer theorems are
reused to invert every Step derivation, including contextual wrappers.

`step_iff` gives precisely:

* any `host fn before [] (returned after r)` produces the exact outer frame,
  reached host store `after`, and native `result r` code;
* `host fn before [] diverged` produces the native invocation self-step.

Returned results are terminal. `result_iff` characterizes **all finite native
runs** to a result, regardless of how many divergence self-steps precede it.
`instantiation_iff` gives existing native Instantiation iff the exact resolved
instance and host returned relation. It retains the entire reached store,
including changes on trap; there is no separate mutable embedder-state field in
this native Store. A one-step counted witness is exposed. If the relation also
allows divergence, `delayed_trace` gives every positive finite length to the
same result. No uniqueness or fixed maximal length is claimed for arbitrary hosts.

`divergence_iff` and `instantiation_diverges_iff` characterize actual infinite
native traces exactly by the supplied host divergence outcome. `blocked_iff`
characterizes no successor by **no host outcome whatsoever**. A partial host
with no response is therefore blocked, not trap or divergence. A nondeterministic
host can simultaneously permit successful void return, changed-store trap,
and divergence. Tests demonstrate all three native outcomes and a delayed trap.

Important typing boundary: raw native invokeHost checks argument **arity**, but
not returned value typing/arity or store extension. Even a non-void value can be
returned from this declared void import by an unconstrained relation; this is
certified as a negative contract control, not described as a type-sound host.
The exact iff intentionally exposes arbitrary `r`. Clients wanting only void
success or trap must supply that host result contract explicitly; no new axiom,
implicit HostOk, totality, determinism, or store preservation is assumed here.
The deterministic void and trap fixtures have exactly one response and prove
exact reached-store/outcome uniqueness by equality with that response.

## Optional bounded runner and observation

The opt-in runner is not an executable evaluator for arbitrary Prop relations.
It takes an explicit selected optional host outcome, certified by ReplyMatches:
`some out` requires the actual host relation at the real call; `none` requires
proof that **all** host responses are impossible. Selecting an allowed branch
does not assume it is the only branch. `run_sound` certifies its native Steps.

Fuel zero leaves the invocation and reports fuelLimit, regardless of response.
One attempt with a returned outcome leaves the exact complete phase and store,
but reports fuelLimit; two observe returned/trapped. Observation is not another
native reduction. A certified absent response reports noResponse with the
unchanged parked invocation. A selected certified diverged outcome performs
self-steps and consumes any finite fuel, reporting fuelLimit; actual divergence
is justified separately by the native iff, not inferred from fuel exhaustion.

Tests cover exact deterministic void/trap outcomes with visibly changed globals,
non-void raw-host behavior, no-response blocking/no Instantiation/no divergence,
coexisting return/trap/divergence, delayed native trace, import failures and
frontier/preparation, runner response contracts and fuel controls. Previous
nop-success and unreachable-trap roots remain unchanged.

## Reproduce and frontier

Fresh base main: `27c158f9f5` (full SHA in Git history). Isolated checkout only;
no shared runtime, host, ToCore, default exports or dependency locks edited.
No overlapping native-host-start PR appeared in the inspected open PR list.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Fourteen public theorem boundaries have allowed-only transitive axiom audits.
These are focused local checks, not a claim of full local make check.
Still outside this slice: name-based embedder linking, general imports and
re-exports, defined starts calling hosts through nested contexts, richer host
contracts/typed-store results, W2 transport and unrestricted native reflection.
