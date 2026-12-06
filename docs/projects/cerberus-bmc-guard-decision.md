# Decision value of the captured upstream branch

This increment interprets the [actual queued guard slice](cerberus-bmc-guard-binding.md). It proves a value theorem over **all** valuations of the admitted transcript fragment, not a readout from a chosen SMT model. It does not yet prove all-six-row activity equality or upstream VC parity.

## Validated input and semantics

`Semantics.Holds` requires the exact queued decision and **every queued support clause** to evaluate to `true`. It does not substitute the constructed, pre-simplification terms. `Decision.Matches` recognizes the specific queued terms used in the proof, including the names/sorts of the primitive read, the decision and the cast operands, and the literal in the checked typed shape. It is decidable and checked against the `GuardBinding.link` result. This is a pinned recognition profile, not a generic guard compiler: changes to the relevant clause syntax or SSA names must be checked as a new profile, not treated as equivalent by name similarity.

The evaluator handles the v1 Boolean, integer and datatype fragment. It distinguishes `Loaded_Int` specified and unspecified values and accesses the actual integer only on the specified constructor. On an unspecified datum, `get_Int` denotes an **arbitrary fixed function of the type-code payload**; the proof never requires a particular value there. Integer modulo at a zero divisor also has an arbitrary fixed result. The type-code algebra names the constructors used by the transcript and leaves other type-code values opaque; this is not a formalization of the full Z3 datatype or solver semantics. `ite` takes only the selected branch.

## Where the decision comes from

`Decision.linkedDecisionValue` proves that the observed decision is `z == compare` whenever the paired, checked primitive read is `specified_Int(z)`, `z` is in the admitted signed range, and the valuation satisfies the whole exact queued slice. The compare literal's range is already checked by `Branch.Shape`. The proof uses the following positively recognized clauses:

| Queued slot | Fact used |
| --- | --- |
| 64 | The first comparison receives the primitive read and the typed literal, both specified. |
| 62 | The guarded `get_Int` bindings recover those two integers. |
| 65 | The two narrowing expressions take their in-range arms; equality produces a specified `0` or `1`. The second operand of the next comparison is specified zero. |
| 52, 66 | Extract the specified operands of the equality-to-zero check and narrow them in range. The tested intermediate value is again specified. |
| 41, 42 | Extract its integer and take the specified arm of the actual truth-conversion `ite`. Negating equality to `1` here recovers the first comparison. |

The other clauses are retained and required by `Holds` but are not needed to derive the result. In particular, no signed-overflow remainder arm, arbitrary unspecified accessor result, `End` choice, or signedness Boolean is used in the derivation.

## External bounds, not inferred from the slice

`Decision.Bounds` explicitly relates the captured `ivmin`/`ivmax` constants to the range in the checked shape; the range must also include `0` and `1`. These are not inferred from the desired decision or from a model. In the pinned source, the `Civmin`/`Civmax` cases in `backend/bmc/bmc_incremental.ml:1300–1324` select the signed type's map entries. `backend/bmc/bmc_common.ml:405–526` constructs `ImplFunctions.ivmin_map` and `ivmax_map`, asserts their values from the target integer implementation, and includes those assertions in `ImplFunctions.all_asserts`. `backend/bmc/bmc.ml:279` adds that list separately from `BindLet`. The captured queue does **not** contain those global assertions. The theorem exposes the corresponding bound facts as assumptions, without claiming a Lean correspondence theorem for that setup list. Capture/run provenance is the same as for the guard transcript; this increment writes no new upstream overlay.

## Both decisions and remaining scope

`tests/cerberus/BmcGuardDecision.lean` checks the full queued slice against independently constructed valuations with primitive read `17` (true) and `18` (false), plus the signed-32 endpoints. Flipping only the decision in either valuation is rejected. These are satisfiability checks of the *captured slice*, not claims that both reads are possible in the full memory model for the same initializer.

Next, use this decision result to discharge the captured scope/continuation guards, including the final load and the initial/prefix rows, and prove conditional equality of the entire activity mask. That proof should keep its own initial/memory and continuation premises explicit. No unconstrained load-to-initializer equality, full assertion parity, or result-extraction equivalence follows from the present theorem.

```sh
lake build --no-cache --wfail +tests.cerberus.BmcGuardDecision
```
