# Inferring Peggy layouts from a checked primitive loop

`Cost.Bundle.Worklist.Generate.Infer.select` takes a checked replay receipt
and a Nat-valued scorer. It infers layouts from the replayed graph and uses
the replayed classes in the existing `Generate.Multi` wiring, legality,
reversion and selection pipeline. The generator provides the representative
rows and resolves the operand and root addresses.

Inference first runs `Region.Bundle.extract` on the endpoint's original
wiring. This requires the existing checked single parentless primitive loop,
with one θ per input slot and an ordered nonempty tuple of θ samples at a
common pass. If this seed check fails, inference produces no layouts.

The shared layout retains each address once, in first-occurrence order.
It takes the ordered result references, pass, negation and guard rows,
initializers, carried θ rows and next-state references, followed by the
binding rows of the checked guard and update schedules. Keeping every
carried update preserves the emitter's loop boundary even for slots that
are absent from the result tuple. Layout generation drops other table rows.
Materialization still sees the original ordered root tuple, including repeats.

For each primitive bound by the update schedule and used by at least two
of its primitive operand occurrences, inference considers one additional
layout. It appends one copy of that source representative and varies the
second update use, in schedule and operand order. The consumer must differ
from the producer. Every producer operand must be a carried θ or a binding
earlier in the checked update. The first type- and class-compatible address
for each operand must represent that exact source dependency. Missing rows
and class defaults that substitute a different source address exclude the
copy layout. Both instances of the producer use the same ordered defaults.

The existing `Multi` enumerator uses the replayed classes and types to
choose every compatible binding for the consuming port, including the
copied row. A copied row can remain unused in some admitted candidates.
Candidate admission still checks demand and feedback ranks, row and root
class provenance, and that the graph can be scheduled and reverted as one
ordered primitive loop.

This space contains one shared layout and one copied layout per eligible
primitive, with `m` or `m + 1` rows for `m` retained addresses. It uses no
enumeration cap. `mem_uses` and `copySite_iff` characterize the discovered
use. `duplicateAt_spec` checks the representative list and the translated
typed port. `copyAt_iff`, `mem_layouts` and `mem_fromSlice` characterize
which copy layouts appear. `copyOperand_resolves` proves that every chosen
producer instance resolves every ordered operand to its exact source
dependency from the earlier scope. `Multi.mem_pool_iff` gives candidate
coverage before admission.
`Infer.select_admitted` and `Infer.select_min` give checked selection and
a score bound over admitted materializations of the inferred family. The
selector keeps its first-minimum policy. Alternatives that require several
copies, a different consumer occurrence, a different seed loop, or a
different choice of retained class representatives are outside this space.

Both checked replay statuses permit selection. For a numeric receipt,
`CheckedReceipt.observe_eq` applies to the selected value. It preserves
ordered Figure 11 observations at every index, including undefined results,
given well-founded original demand, valid original classes for the model
and input, and a zero opcode defined with value zero. `observe_of_exec` relates
successful execution of emitted SIMPLE to those observations under the
shared-pass Boolean negation law. The combined receipt analogues use
their existing factor and scaling premises.

The zero-sample regression still selects sharing over a live constant
copy. A second fixture uses a binary partial primitive whose operands are
the live counter θ and an earlier constant binding, in that order. The
three admitted wirings have primitive-row scores `5, 6, 6` and update
binding counts `3, 3, 4`. The third wiring evaluates two live instances
of the primitive with the same ordered dependencies. On input `[7, 17]`,
all three emit `[1, 17, 1]` and the selector chooses cost 5. On `[8, 17]`,
all three encounter the undefined primitive at counter value 4 and return
`none` within a budget of three loop steps. The observation proof at that
input uses the receipt theorem, which compares partial Figure 11 values
without assuming primitive totality. The SIMPLE execution implication
still requires successful execution and the negation law. A copy request
is rejected if the constant row is absent from the retained table or
unavailable in the earlier update scope.

[Definitions](../../../Silmaril/SSA/Peggy/SimpleValidation/Cyclic/Cost/Bundle/Worklist/Generate/Infer/Defs.lean) ·
[Theorems](../../../Silmaril/SSA/Peggy/SimpleValidation/Cyclic/Cost/Bundle/Worklist/Generate/Infer/Thms.lean) ·
[Regression](../../../tests/ssa/PeggySimpleValidation.lean)

```sh
lake build --wfail +Silmaril.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Infer.Thms PeggySimpleValidationTests
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/PeggySimpleValidation.lean
lake env leanchecker --fresh Silmaril.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Infer.Thms
lake env leanchecker tests.ssa.PeggySimpleValidation
```
