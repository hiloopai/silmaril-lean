# Checking the Lemon normalization of logical action rows

`Normalization.Image` connects a finite array of precedence-resolved logical
rows to the sparse normalized input consumed by the policy certificate.
The image uses the sparse runtime's logical state indices and source
production occurrence IDs. When the source witness enumerates kernels in
a different order, `StateOrder.Exact.of_check` verifies both inverses of the
permutation and fixes state zero. `StateOrder.relabel_at` moves each row and
renames all of its shift targets while retaining the ordered cells. Supply
rows in increasing symbol code order, with the precedence survivor order
within each symbol. Supply the symbol order from the profile artifact.
The checker verifies the order and the bounds on the named actions. The
provenance of the shifts and reductions belongs to the LR and precedence
certificate. [Public theorem header](../../../Silmaril/Formats/Lemon/Table/Runtime/Normalize/Certificate/Thms.lean)

For each row the checker selects the first eligible reduction with maximal
frequency. A production of the start nonterminal is ineligible. A shift on
the wildcard suppresses the default. Removing cells with the winning
reduction yields the residual row. A default with no residual shift or
reduction gives an auto-reduction, which every shift to that state uses.

The row image takes the sparse retained-state set as input and checks that
every omitted state is an auto-reduction. The independent resort checker
determines the exact retained set from a certified original order.
The sort fixes state zero. It compares the nonterminal action count, then
the terminal action count, then the original discovery index, all in
descending order. Both state permutations are checked on their full
domains. The checker removes the maximal auto-reduction suffix while
keeping the initial state, checks presence at every sorted position, and
identifies the retained prefix. `Exact.cutoff_eq` proves the count produced
by the tail-elision loop, and `Exact.retained_eq` proves the resulting
sequence of logical state IDs.
The discovery replay checks the original indices using the exact LR graph.
It visits the targets of whole slots depth-first, in first-occurrence order
in the sorted item closure. [Discovery](../../../Silmaril/Formats/Lemon/Table/Runtime/Normalize/Certificate/Discovery/Defs.lean) · [Resort](../../../Silmaril/Formats/Lemon/Table/Runtime/Normalize/Certificate/Resort/Thms.lean)

The final surviving action for a symbol supplies its direct cell, including
an explicit error when that is the survivor. A goto can copy the first
action at the rule's LHS only when its current action is a shift into the
auto-reduction for that rule, the rule has no C code, and the entire RHS is
the current nonterminal. Each step stays in the same exposed row. The
checked occurrence chain lets the grammar derivation restore the unary
tree nodes while preserving the callback trace at the normalized runtime
boundary. A goto into an auto-reduction that cannot be folded retains the
reduction as a pending goto. [Normalized policy and observations](sqlite-lemon-normalized.md)

`checkRange_sound` certifies a window. With `Image.of_check`, adjacent
32-row windows cover every logical state and the shape check establishes
absence outside the logical state domain. Each retained row agrees at all
direct keys, including keys absent from both supports. The separate fold
scope check rejects metadata on missing gotos, pending controls and other
non-state controls. Runtime terminal lookup priority, reverse edges and
trace behavior are handled by the normalized policy certificate.

```sh
lake build --wfail +Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Tests \
  +Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Thms
```

## Pinned SQLite profiles

The pinned default and extended statements use
`Pinned.Actions.Default.rows` and `Pinned.Actions.Extended.rows` directly.
These are the ordered `Key × Action` survivor lists from the source
precedence certificate. Each is relabeled through a checked bijection
before normalization. Lean verifies symbol-code equality with the
emitted snapshot and replays 28 windows per profile, covering 867 default
and 879 extended logical states. The exact retained counts are 600 and
611. Both statements target the installed normalized policy inputs.
[Source precedence](sqlite-lemon-actions.md) · [Pinned normalization](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Normalized/Logical/Thms.lean) · [Emitted bridge](sqlite-lemon-emitted-bridge.md)

The native extractor proposes the state permutations and intermediate
discovery cursors. The kernel checks both directions of each permutation,
every row and shift target, the discovery steps, and the final sorted
prefix and omitted suffix. `default_retained` and `extended_retained` identify
the C index-to-logical-ID arrays with the exact prefixes computed by the
formalized tail-elision loop. The regeneration command separately checks
that the witness files reproduce from the pinned public export. These are
data and ordering claims at the FindActions and compressed-table boundaries.

The emitted replay bridge gives total runtime query and observation equality
after translating state numbers to the common logical IDs. The bounded
source-stream theorem uses that query equality, the policy checks and the
abstract syntax hooks. The exact sort and truncation describe the pinned
normalization model. General refinement of the native generator's C
implementation and byte-for-byte reproduction of generated C are outside
these Lean theorems. [Emitted replay](sqlite-lemon-emitted-bridge.md) · [Source loop](sqlite-lemon-source-loop.md)

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Thms \
  +Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Tests
bash tools/sqlite-lemon/normalized-input.sh --check-order
```
