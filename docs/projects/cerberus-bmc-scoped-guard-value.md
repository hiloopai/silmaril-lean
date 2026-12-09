# Cerberus BMC: scoped guard values from a specified read

This bridge is for the existing parameter-free writable signed-`int`
reader and its accepted store prefixes. It does not add new syntax.

## What the pin does

At `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, in
`backend/bmc/bmc_incremental.ml`, the SSA pass resolves each `PEsym` in
its current lexical scope (around 786); the typed Core key checked here
is not the resulting SSA key. The Z3 expression pass stores translated
pure expressions at pure UIDs (`1462`). In `z3_e`'s `Eif` clause
(`1825–1835`) the translated condition and `mk_not` of that condition
are registered under the **effect** UID, even though the condition
itself also has a **pure** UID. Both effect arms are traversed.

The memory `Eif` (`4195–4213`) visits the arms from the same saved memory,
looks up the pure condition UID in the translated expression table,
and selects between the resulting memories with that Boolean and its
negation. It guards the arm bindings by implication. The action `Eif`
(`4893–4901`) instead looks up the *registered pair* at the effect UID,
after visiting both arms, and `guard_action` (`4527`) conjoins each member
with the child's existing guard. Neither consumer interprets a signed
integer comparison directly. In particular, signed bounds and UB facts
are not extra Boolean conjuncts of the condition. Bounds come from setup;
ordinary `BindLet` equations and tracked `BindAssume` facts have distinct
solver roles (`2156–2161`, `2245–2250`, `2565–2570`, and the solver setup in
`backend/bmc/bmc.ml`). Memory bindings and later VCs are not guard values.
Evaluating an expression in a witness valuation is a separate operation.

## Checked interface

`GuardValue.site` takes the accepted reader's effect syntax and checks
both typed `equality` scaffolds, their literal and zero operands, the
`truth` case and the final Boolean reference. `selectSuffix` already
checks the load/slot, converter identities and globally distinct local
keys. The path includes the relocated reader root. `Site.at` admits only
that path and that typed Boolean reference; it is not a Boolean callback
on every condition. `Site.value` rejects unspecified and out-of-range
reads and requires the literal, 0 and 1 to be representable. It implements
the normalized specified case: compare the loaded integer to the checked
literal, compare that 0/1 bit to zero, and negate the outer bit-as-truth.
`normalized_eq` proves the reduction to the direct comparison.

`Producer.Scoped.buildFromRead` feeds this evaluator into the composed
projection. Its other inputs remain occurrence emissions, effect-inline
admission and pure expansions. A specified read is an input, not a claim
that some execution supplies it. A checked read from the unchanged
projected receipt exercises the same raw/projection comparisons as before.
Separate synthetic equal and unequal reads select opposite actions while
retaining both positions; an out-of-range read is rejected.

`GuardValue.agrees` reuses `GuardBinding.Semantics.Decision.decisionValue`
for the exact matched queued terms, not a second proof of signed
narrowing and destructuring. The hypotheses are the *structural* term
match, a single valuation satisfying the queued decision/support,
its target bound constants, and that very valuation's specified load
operand. No premise says that the condition has the expected Boolean.
`guard_pair` separately accounts for the negation and inherited guard
conjunction. `registered_value` states the remaining provenance as
structural lookups: the Core occurrence must translate to the matched
condition at the pure UID and its effect UID must receive the registered
pair. The queued-slice regression compares source-backed and SMT decisions
under synthetic valuations for both truth values and both signed endpoints. No
installed UID/SSA or full solver-model/VC correspondence is claimed.
