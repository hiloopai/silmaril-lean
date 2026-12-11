# Native V1 SOS: administrative-frame trap propagation

This is an opt-in continuation of [#9799's empty-frame slice](wasm-v1-empty-frame-sos.md),
not a change to its API or the runtime. Public statements live in
[FrameTrap/Thms](../../../Silmaril/Wasm/V1/SOS/FrameTrap/Thms.lean).
The implementation is independent of the Core adapter's `step_iff`.

## Domain, rules and state

`Rule.trap` is the independent zero-premise rule

```
(store, outer, [frame n inner [trap]]) -> (store, outer, [trap])
```

for **every** natural result arity `n`. The entire store and outer frame are
preserved, the inner frame is discarded, and the residual code is exactly the
singleton trap. This agrees with the existing native `PureStep.frameTrap`,
lifted by native `Step.pure`. There are no store validity or host assumptions:
no store operation, host call, memory access or numeric operation occurs.

`Rule.base` composes with the independent EmptyFrame rules. Admission accepts
exactly empty code, a singleton empty administrative frame, a singleton trapped
administrative frame, or a singleton top-level trap. `step_iff_rule` proves
both executable/rule directions; `step_iff_native host ha` proves both directions
against the existing **native V1** `Step host` on admitted sources, with the
complete successor configuration (not just projected observations).
Native completeness uses existing native frame inversion, plus new native
proofs that singleton traps cannot step and that a trapped frame's only successor
is the exact configuration above. No other topic's proof internals are imported.

## Observations and bounds

| Configuration | Positive-fuel observation |
| --- | --- |
| `[]` | `returned` (void only) |
| `[frame 0 inner []]` | one reduction to `[]`, then `returned` if another attempt remains |
| `[frame (n+1) inner []]` | `blocked`, as in EmptyFrame; native stuckness remains available there |
| `[trap]` | `trapped`; `trap_no_step` proves native terminality |
| `[frame n inner [trap]]` | one reduction to `[trap]`, then `trapped` if another attempt remains |
| anything else | `outside` |

Zero fuel is always `fuelLimit` with unchanged residual. One attempt at a trapped
frame yields `fuelLimit` **with the propagated-trap residual**, not an observed
`trapped` stop. `trap_trace` states the exact result at any bound of at least two
attempts; `trap_steps` supplies the corresponding native finite-trace witness.
`run_sound` supplies a finite native trace to the exact residual at every bound,
including outside/blocked/fuel-limit stops. It is not unrestricted run reflection,
termination preservation, or a statement that a fuel-limited run diverges.

Explicit source `return_`, including inside a frame, remains outside this profile.
Source `unreachable`, nested labels/frames, trap tails/value prefixes, host calls,
initialization/start, memory and general W1/W2 transport remain future work.

## Reproduce and audit

Pinned main base: `f9d9303747f0e63c95fb8ab09a32b51fb205bfbd`.
The previous slice supplies the historical provenance; this increment is freshly
written against current native execution constructors and inversion theorems.
No runtime, host, ToCore, default export or dependency lock is changed.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.FrameTrap.Tests
make check CHECK_TARGETS=+Silmaril.Wasm.V1.SOS.FrameTrap.Tests
```

`trapped_iff` additionally characterizes the immediate trapped observation exactly
as singleton-trap code. The test module prints transitive axioms for all seven
public theorems: only
`propext`, `Classical.choice` and `Quot.sound`. Regressions include zero/one fuel,
positive-arity trapped-frame admission, positive-arity empty-frame blocking,
void return, observed top-level trap, and out-of-slice explicit returns both
inside and outside a frame. The exact any-arity two-attempt result is universally
proved by `trap_trace`. CI selects its normal affected-module scope; a full local
`make check` is not claimed.
