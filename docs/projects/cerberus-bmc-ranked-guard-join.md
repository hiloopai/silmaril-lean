# Cerberus BMC: ranked read to scoped producer

`Generic.GuardJoin` connects the checked ranked-chain preexecution to
`Producer.Scoped.buildFromRead` for the same accepted typed spine, at any
admitted prefix length. It does not change the signed-parameter lane.

## Shared interfaces

- The occurrence key is `(owner, effect-child path)`. Allocation at the
  initializer's Create path is generic ID `0`. Local rank zero is the
  explicit initializer store and has generic ID `1`. Remaining ranks
  use `rank + 1` and the checked typed reader/prefix paths. These paths
  include both store arms, including the inactive one. `inputs` resolves
  reader emissions by applying the supplied UID map to these paths and
  looking up the requested UID. No receipt, output row zipper, or
  incoming cache is involved. `emitted_at` gives the exact per-occurrence
  emission when its UID is unique among reader leaves.
- `selectedRead` indexes the fixed scalar store-payload table by the
  *candidate's guard-read RF selector*. It does not read an assigned
  condition Boolean or treat the fixed payload as a fresh SMT variable.
  `selected_local` and `selected_pinned` prove this value is the expected
  guard read for, respectively, an accepted local witness lifted to the
  same inventory and a candidate with reflected active-read agreement.
  The latter selects the latest prefix store, or the explicit initializer
  store if the prefix is empty, never the unspecified Create.
- `run_local` connects that operand to the checked condition evaluator
  on the accepted spine. Its explicit bounds require the read and
  literal to fit and the range to contain 0 and 1. The guard equals the
  ranked arm decision. `inventory_ids` characterizes the static and
  active ranked reader IDs in order; `inventory_active` identifies their
  flags with the checked generic preexecution's actual valuation.
  `reflected_run` uses the existing arbitrary-assignment reflection to
  show that the decoded model feeds the same read and gives the same
  scoped computation as the lifted local witness. It makes no claim of
  equality on inactive selectors or clocks.

The condition model is source-normalized. No captured queued-condition
match is a premise of `PreexecSmt` reflection. Conversely, the separate
queued guard theorem still needs its structural matches, same-valuation
bindings and target-bound facts; the ranked script does not discharge
those obligations. The local scoped computation still needs UID, fuel,
and inline-expansion supplies; actual allocator, SSA and prepared library
realization remains external.

## Relation boundary and regression

`BmcOperationalComparison` runs the composition with synthetic UID and
binder supplies on the zero-prefix case and on nonempty prefixes with
both equal and unequal reads. The two-store 17→18→17 case also runs from a
decoded satisfying pinned assignment with altered unused selectors and
clocks. It uses existing typed/runtime inputs, not receipt relations.
It compares the full ordered static activity list, raw candidate product
order, post-projection `po`, and projected `ctrl`. The raw comparison is
against `Generic.source.order`; the projected one is against
`Generic.preexec.po`, not the active ranked structural order or CAT's
`sb`. Unchanged receipt checks remain separate.

These relational comparisons are executable regressions, not universal
alignment theorems on `Scoped.build` outputs. The remaining proof is to
relate the full expanded action/taint walk to the normalized ranked
inventory and relations under the occurrence map, including the raw
candidate order, thread filtering, promoted map roles and dependency
restriction. There is no whole-checker parity or completeness claim.
