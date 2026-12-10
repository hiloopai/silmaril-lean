# Native V1 SOS: empty-frame boundary

This opt-in W1 increment uses [EmptyFrame/Thms](../../../Silmaril/Wasm/V1/SOS/EmptyFrame/Thms.lean).
It does not complete W1 or W2 of [the acceptance plan](../compilers/python-sos-acceptance.md).

## Exact domain and observations

The independent `Rule.done` has no premises. It removes one empty administrative
frame of result arity zero, retaining the *entire* store and outer frame exactly.
`step_iff_rule` proves both executable directions; `step_iff_native` proves both
directions against existing native `V1.Execution.Step host`, provided `admitted`
returns true. Admission accepts only empty code or a singleton administrative
frame with empty body. Result arity may be any natural number. Neither store
well-formedness nor restrictions on the host relation are needed: no lookup,
allocation, memory operation, numeric operation or host call occurs.

An empty code list is `returned` (only the void result); an empty frame with
positive result arity is `blocked`, and `blocked_no_step` proves native
stuckness. All other syntax is `outside`, **including trap and explicit return
instructions**; neither is misreported as returned or blocked. No source
initialization or start execution is covered. This is the void administrative
completion boundary, not a general return theorem.

`run_sound` gives a finite native trace to the exact residual for every bound,
including out-of-slice inputs. `return_trace` gives the exact returned residual
after two attempts. One attempt completes the frame but yields `fuelLimit`;
a second observes the return. Zero fuel never observes the input. A fuel limit
is not divergence. No termination preservation, unrestricted reflection,
Lime1/Core transport, host behavior or denotation agreement is asserted.

## Provenance and non-overlap

Fresh implementation against native execution at main
`d94a666e14d9f763e954e49be7185286ec9ef24c` (use the git parent as authoritative).
The authorized legacy baseline is
[hiloopai/silmaril@cc9b669](https://github.com/hiloopai/silmaril/tree/cc9b669ac91832336c04eac000dbc9cf34913bd9).
Its V1 and Lime1 SOS rule files were accessible and inspected as an inventory;
no legacy implementation was copied. This narrower implementation uses the
existing native frame inversion theorem, not the Core adapter `step_iff`.
No runtime/adapter behavior, default exports, dependencies or host-call lane
files are changed. The existing V1 callout module explicitly provides no
executable V1 stepper; this module is a separate guarded opt-in executable.

## Reproduce

With repository-pinned Lean/Lake:

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.EmptyFrame.Tests
make check CHECK_TARGETS=+Silmaril.Wasm.V1.SOS.EmptyFrame.Tests
```

Tests distinguish zero fuel, residual-after-one-attempt, blocked arity, outside
trap and outside explicit return. The test module prints transitive axioms for
all new nontrivial public proof boundaries; only `propext`, `Classical.choice`
and `Quot.sound` occur. Full `make check` is left to CI's selected scope.

Remaining frontier: nonempty return values, explicit return unwinding, traps,
nested contexts, source initialization/start, calls/hosts, memory and numeric
rules; labelled finite runs, divergence, instantiation and W2 transport.
