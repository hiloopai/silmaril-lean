# W2: genuine nop-only successful starts

Opt-in API: `Silmaril.Wasm.V1.SOS.Success.Thms`.
Complements [actual trapped starts](wasm-v1-instantiated.md), without changing
their semantics or observation. Uses the earlier actual **NopFamily** source,
not a fabricated prepared witness or a synthetic comparison runner.

## Exact domain and result

Every host-function carrier H and prefix length n. Empty original store and
imports; source and intermediate hosts noHost; target host explicitly noHost;
Core Profile.spec. Target module is `(NopFamily.sourceModule n).toLime.toCore`.
The genuine earlier native module has a void zero-local defined start whose body
is `List.replicate n nop`, including the genuinely empty body when n=0.

For **every** c admitted by actual Core.Instantiate on that domain:

```lean
behavioursOf .spec Reflection.targetHost c = {Behaviour.returns []}
```

Actual Core.Diverges is excluded. Existence of admitted entries is proved for
every n, and Instantiate iff equality to the unique canonical start entry is
proved. No target execution, success, termination or determinism premise is
assumed, and no observation label is excluded.

`instantiated_native_result_iff` reflects any translated native-runtime result
at any such admitted Core entry iff the earlier **real native Instantiation**
returns that result with its actual prepared store/module. The native theorem
used is FamilyInversion.instantiation_iff over NopFamily, not a new synthetic
success relation. The result on both sides is exactly void success.

## Named representation boundaries

These are different existing types and are named explicitly:

| Name/boundary | Representation |
| --- | --- |
| Success.nativeResult : Runtime.Result | values [] (native numeric Value list) |
| Success.coreResult : Core.Result | values [] (Core.Val list, including references in general) |
| Core administrative terminal code | [] = coreResult.toAdmin |
| Success.observation : Behaviour Core.Val | returns [] = coreResult.toBehaviour |

`representations` proves the mapping square: nativeResult.toCore = coreResult,
coreResult.toAdmin = [], coreResult.toBehaviour = observation. No host Unit
value, numeric zero, trap, exception or fuel-limit marker is substituted for
empty values. Nonempty Core values, including reference values, are excluded by
the finite-result theorem, not merely nonempty numeric results.

## Actual instantiation and residual reasoning

As in #10031, inversion of actual Instantiate.run forces the empty initializer
relations to their nil constructors. Real allocModule? computes the actual
allocated closure/store/module exactly. Entry code is singleton module-index
call 0, not assumed equal to the mapped prepared invocation. All actual call
steps resolve to the real function-address reference/callRefType pair. Public
call_ref inversion then enters the stored Wasm closure, actual call frame and
label. The actual native/Lime1/Core bridge supplies non-vacuous admission:
native success is proved by the predecessor and all empty-store instantiation
bounds are explicitly discharged for this success module.

| Actual residual | Rank |
| --- | --- |
| call 0 | n+4 |
| mapped function-address/callRefType invocation | n+3 |
| FRAME 0 (LABEL 0 nop^k) | k+2 |
| FRAME 0 [] | 1 |
| [] | 0 |

The existing local Termination proof is reused via two small public opt-in
wrappers: `framed_nop` for arbitrary nop continuations, and `frame_label_inv` for
actual frame/label context inversion. No other topic's Proofs/Raw is imported.
The prior trap proofs themselves are unchanged. New empty-label/frame exit
inversion accounts for **all** exit constructors. Empty administrative code has
no Step; an empty LABEL must exit by label-vals, and the resulting empty FRAME
must exit by frame-vals. These are real reductions, not reflexive observations.
In particular the final nop has an empty continuation: its witness uses the bare
nop rule rather than an impermissible empty ctxt-instrs wrapper.

Every actual Core Step from the invariant strictly decreases rank and stays in
it. Every reachable configuration is covered. Well-founded induction excludes
all actual infinite traces independently of fuel or finite success. A real
Core trace to empty result code is separately constructed. First-non-value
analysis of every residual excludes all other finite results. Splitting the
existing public behavioursOf into finite results and actual divergence then
gives exact singleton successful observation equality for all admitted entries.

## Limits and preservation

No arbitrary compatible-host erasure, nonempty-store extension, broader function
bodies or unrestricted W2 closure. No cross-language raw-state equality or equal
primitive step-count contract. The successful native fuel controls remain
separate from Core reductions and from infinite traces.

No shared runtime/adapter/host/semantics/default exports, region/dependency locks
or roots change. Only opt-in Success modules, two local Termination theorem
wrappers/proofs and scope documentation change. /work/repo remains untouched.

## Checks

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.Success.Tests Silmaril.Wasm.V1.SOS.Instantiated.Tests Silmaril.Wasm.V1.SOS.Termination.Tests Silmaril.Wasm.V1.SOS.Reflection.Tests Silmaril.Wasm.V1.SOS.Transport.Tests Silmaril.Wasm.V1.SOS.CallerStart.Tests Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.Success.Tests +Silmaril.Wasm.V1.SOS.Instantiated.Tests +Silmaril.Wasm.V1.SOS.Termination.Tests +Silmaril.Wasm.V1.SOS.Reflection.Tests +Silmaril.Wasm.V1.SOS.Transport.Tests +Silmaril.Wasm.V1.SOS.CallerStart.Tests +Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Tests: zero/four-prefix actual admission, successful observation equality and
real Core trace; all admitted-entry no-divergence and native success reflection;
no traps/throws/divergence or nonempty returned lists; actual label/frame empty
cleanup and no terminal self-step; representation square; complementary actual
trap singleton set; unrelated actual noHost loop divergence; genuine native fuel
observation distinction. All ten predecessor roots retained. Eighteen transitive
public API axiom audits (sixteen Success boundaries plus two factored wrappers)
are restricted to propext, Classical.choice and Quot.sound. These are focused
checks, not a full local suite.
