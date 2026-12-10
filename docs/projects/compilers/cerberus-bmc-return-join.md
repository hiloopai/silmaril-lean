# Original enumerator return binding

For the six-row writable-global fixture, `BmcRet.do_file` creates a fresh return constant for reader body UID 104. It returns the constant and a list of bindings; `do_ret_cond` keeps the constant and simplifies the bindings before they are installed. The first installed return slot (174) is `true`; it is not a branch or return equality. The second (175) binds the original constant to the signed-int converter expression. This is not an equality inferred from the value printed by the tool.

The opt-in overlay checks the identity of the actual constructed/simplified BindLet inventory, selected installed assertions in the enumerator's pre-block snapshot, and the return constant on the installed equality LHS. It checks that BindLet local slot 7 (absolute 100) has the actual Common row-5 primitive AST as its right operand. The guard is the actual row-5 guard term from the same `GenericModel` call, not the trivial first return assertion. BindLet slot 5 (absolute 98) destructs the specified input into the converter's integer. The sidecar retains BindLets 0–7, installed signed bounds 2/18, both return slots, the constructed forms, and no-completion ground readouts of constants in this slice. Unassigned inactive arithmetic parameters are omitted. Existing assertion/return/block receipts are unchanged.

Lean matches full typed installed trees, including the unselected constructor and range-conversion branches. It checks the selected slot roles, ordinals and receipt links. Actual Z3 identity across snapshots is an observer check, not inferred from portable term-table indices. `ReturnJoin.transport` decodes the selected scalar and pointer constants into the existing CAT/RF/PNVI/guard environment type. `satisfied` evaluates the installed roots and the active guard using that environment; `checkReadouts` checks the reported values separately. This stage does not admit the environment's unobserved coordinates. Later transport and premise checks for guard, setup, bounds, PNVI, write, RF, location, CAT and graph must use the same final environment, not a separately chosen solution with the same return value. Append `return.sexp` after `projected.sexp` in `CheckSkeletonCorrespondence` for the structural join. `BmcReturnJoin` admits the selected slice and exercises wrong result, source, constructor, branch, guard, and slot mutations.

The binding theorem uses the installed load connection, destructor and return equality. When the primitive is specified and within the shared signed bounds, the converter chooses the specified/in-range arm and binds the original return expression to that primitive. Neither coincident extracted constants nor a solver status is a premise. `original_of_selected` composes with the exact CAT selection theorem's `Selected` result in the same valuation and yields `specified_Int 23` under the return constraints and range premises. This is independent of the conditional Raw schedule and initialization premises. Numeric PNVI addresses are not Raw addresses.

## Source-selected return-prefix certificate

`ReturnJoin.original_of_selected` already derives the return from the
selected primitive **assuming** truth of the installed load, destructor and
return equations. `Admission.ReaderLinks.result` obtains selection and return
from the existing checked admission table, which also checks readouts.
`ReturnJoin.Prefix.of_selected` starts instead with the semantic selection
result and checks **all twelve installed roots** in one converter-local
extension: implementation slots **2/18**, BindLet **93–100**, and return
**174–175**. It reuses `ReturnJoin.exact` and the input part of the same
Enumerator/Projected join, with no extracted value or ground constant
readout as a premise. The theorem supplies evaluation to true for every
root in the linked slice and evaluates the original return to
`specified_Int 23` in that same extension.

The extension copies the selected row-5 primitive into the converter input
and uses its integer for the destructor variable and original return. It
chooses both widths as `1 + hi - lo` and both remainders by modulus; it writes
only these seven converter-local symbols. Bounds, pointers (including the
actual alias at slot 99), guards, primitives, CAT relations and clocks are
inherited, not supplied by the converter. The regression removes all seven
symbols from the seed table, re-establishes selection from the non-return
source premises, and ignores the return receipt's constant/readout fields.
Changing the signed remainder leaves the guarded roots and return 23 true
on the in-range branch, but the certificate rejects the noncanonical
intermediate. Canonical arithmetic is a witness choice, not a claim that the
native in-range equations uniquely force these values.

For context, the [Enumerator inventory](cerberus-bmc-enumerator.md#original-slots-and-return-construction)
records 1,315 original pre-block roots (function 484, iteration 0): setup
**0–92**, BindLet and return **93–175**, Common/setup **176–501**,
CAT verdicts/definitions/export **502–1311**, and PNVI trailer **1312–1314**.
These are native audit windows, not a Lean exhaustiveness certificate.
Remaining work includes setup and non-return bind coverage, the shared
Common/PNVI interpretation and joining the complete CAT window to it. This
certificate does not cover blockers, post-pop VCs, or whole-query SAT.

Apply `tools/cerberus-bmc/return-v1.patch` after `projected-v1.patch` in a disposable pinned overlay, rebuild, and run `tools/cerberus-bmc/capture-typed-profile.sh --return OVERLAY NEW_OUTPUT_DIRECTORY`. Patch SHA-256: `352a965c61f832fd953dfde70315112603dc5c2dc06531d828ff6900df84bf26`. Fixture SHA-256: `74c87cd294941496a9c47baa072a5197c9eafaabf31ed97dc16a74afbe1cf776`.
