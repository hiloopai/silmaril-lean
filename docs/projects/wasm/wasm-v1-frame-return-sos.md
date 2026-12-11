# Native V1 SOS: structured explicit return with ordered operands

Continuation of [frame-trap propagation](wasm-v1-frame-trap-sos.md), with a
separate opt-in [FrameReturn theorem header](../../../Silmaril/Wasm/V1/SOS/FrameReturn/Thms.lean).
No earlier API, shared runtime, host, ToCore or default export is changed.

## Exact structured admission

`Entry` carries the store, outer frame, inner frame, declared result arity and
an ordered operand list. Its `source` encodes exactly

```
(store, outer, [frame arity inner (values operands ++ [return_])])
```

There is no raw-code parser. The structured entry is the syntactic guard:
no enclosing evaluation context, nested label/frame, discarded operand prefix,
or code tail is supplied by this adapter. The semantic admission is
`operands.length ≤ arity`. Executable outcomes further distinguish:

- equal arity: `next` with exactly `(store, outer, values operands)`;
- too few operands: `blocked`, with a proof of **native** stuckness;
- excess operands: `outside`, **not** native stuckness.

The independent `Rule.returned` has only the arity equality premise.
`step_iff_rule` proves both executable/rule directions; `step_iff_native host ha`
proves both directions against the existing native V1 `Step host` on the
encoded source with admission. It preserves the entire store and outer frame,
discards the inner frame, and retains all result values in their original
left-to-right order. No host compatibility or store validity assumption is
needed: no host/store operation occurs.

Native completeness is not inferred from newly invented rules: it uses native
frame inversion and `PureStep.frameReturn`. The proof excludes any internal
step whose first non-value instruction is `return_`, identifies the native
operand split, and uses the arity bound to show the extra prefix must be empty.
The same proof gives `missing_no_step` for strictly insufficient operands.

This theorem is about native administrative machine states. It accepts arbitrary
natural arity because the existing native constructor does; **it does not claim
that a multi-result source function validates in Wasm 1.0**, whose validated
source result profile is at most one. A non-palindromic three-value regression
exercises result order at this administrative boundary.

## Bounds and observations

`run` performs at most one reduction followed by a return observation. Zero fuel
retains the source and reports `fuelLimit`. One attempt at equal arity retains
the exact result residual but still reports `fuelLimit`; any bound at least two
reports `returned`. `return_trace` states this universally. `run_sound` proves
a finite native trace to the exact residual at every bound, also outside
admission. `residual_no_step` proves the returned value code is native terminal.
There is no unrestricted run reflection, termination preservation or divergence
claim; a fuel limit is never called divergence.

The preceding raw-code FrameTrap profile is intentionally unchanged. Controls
check normal void fallthrough, positive-arity empty-frame blocking, trapped-frame
propagation and out-of-slice top-level explicit return there. This structured
adapter now handles zero-arity explicit return and result-bearing explicit return.
It does not silently widen that older raw-code API.

An excess-operand control both returns `outside` in the adapter **and constructs
a native transition** discarding the extra value. This records why the admission
bound is necessary. Source trap production, general return unwinding through
nested contexts, prefix/tail discarding, initialization/start and W1/W2 transport
remain outside this increment. No host-call lane files are changed.

## Reproduce and audit

Fresh pinned main base: `0f21128c03ac655060511fb53a467e9765fa2b0c`.
Original proofs against existing native execution; historical provenance remains
in the preceding SOS scope documents.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.FrameReturn.Tests
make check CHECK_TARGETS=+Silmaril.Wasm.V1.SOS.FrameReturn.Tests
```

The test module prints transitive axioms of all six public theorems. Only
`propext`, `Classical.choice` and `Quot.sound` are permitted. Tests include exact
non-palindromic result order, explicit void return, missing results, excess
operands, zero/one fuel and unchanged FrameTrap controls. Full local `make check`
is not claimed; CI selects its normal affected-module gates.
