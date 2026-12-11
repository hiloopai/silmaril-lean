# Cerberus BMC: finite Core body to guarded pre-execution

This milestone composes already-lowered symbolic action leaves for a finite, post-inlining/post-SSA **procedure body**. It is not a Core interpreter, a bounded inliner, or whole-file BMC generation. See [definitions and pointwise specifications](../../../Silmaril/Cerberus/Bmc/CorePreexec/Defs.lean), [theorems](../../../Silmaril/Cerberus/Bmc/CorePreexec/Thms.lean), and the [Preexec/CAT regression](../../../tests/cerberus/BmcCorePreexec.lean).

The [checked Core syntax adapter](cerberus-bmc-core-adapter.md) is a separate entry point for a subset of `Core.Expr`. The [direct three-arm fork](cerberus-bmc-core-direct-fork.md) extends one actual-Core shape without translating a flat `Epar` to a nested binary `Body`.

## Pinned phase boundary

The source is [`rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a). [`bmc.ml` schedules](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L283-L312) inlining, SSA, translation to Z3, drop-continuation analysis, binding/VC/return passes, then selects concurrent or sequential generation. The concurrent phase [takes maps from earlier stages](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L235-L259). This Lean slice corresponds to the following part of that phase:

- [`BmcConcActions.do_actions_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4858-L4944) builds action lists, with guards on conditional arms and the right of a sequence. `Epar` allocates threads depth-first even in inactive branches; it does not generate an edge between its branches.
- [`BmcConcActions.do_po_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4995-L5073) generates **candidate** pairs without testing guards or thread equality. Weak sequencing crosses the effective positive left actions with all right actions. Strong sequencing crosses all left actions with all right actions and promotes the left actions in the map consulted by enclosing order construction. It does **not** rewrite polarity in the earlier returned action list. The [UID-to-action-map lookup](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4487-L4503) explains why the promotion propagates through nesting.
- [`mk_preexec`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5418-L5465) partitions and filters the candidates. `Preexec.Source` performs this same stage on supplied IDs and metadata: same-thread pairs become `po`, direct parent/child pairs become `asw` in their original orientation, and dependency candidates are filtered to `po`. [`do_file`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5500-L5523) also collects global/parameter actions and adds prefix pairs; correspondence to that whole call assumes these prefixes are empty. Otherwise this is only its procedure-body contribution, with no initial actions.

## Referee constructors and lowering premises

The referee is the expanded finite tree of pinned [`Core.generic_expr` constructors](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/frontend/model/core.lem#L317-L338). The corresponding Silmaril forms are the `Core.Expr.mk` wrapper and the indicated `ExprNode` constructors in [the public Core syntax interface](../../../Silmaril/Cerberus/Core/Syntax/Defs.lean), defined [here](../../../Silmaril/Raw/Cerberus/Core/Syntax.lean#L317-L343). `Body` is the restricted input **after** supplying the facts below; this milestone does not implement a checked conversion from arbitrary `Core.Expr`.

| `Body` | Pinned Core / Silmaril | Required supplied facts or restriction |
| --- | --- | --- |
| `pure` | `Epure` / `.pure` | Contributes no actions; no pure result is computed. |
| `action` | `Eaction (Paction ...)` / `.action` | The pinned action-map lookup and `intermediate_to_bmc_actions` for this occurrence yield exactly one action with the supplied ID, original polarity and evaluated base guard. The source leaf has no internal `do_po_e` edges. Compare-exchange and multi-action lowerings are outside the fragment. |
| `branch g h l r` | `Eif` / `.if_` | `g` and `h` are the evaluated, ordered `case_guard_map` entries for the occurrence. For source `Eif` they are [the condition and its negation](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1829-L1835); the generator does not compute or validate them. |
| `seq .weak/.strong drop l r` | `Ewseq`/`Esseq` / `.wseq`/`.sseq` | `drop` is the evaluated `drop_cont_map` fact for the left expression; the right guard is `!drop`. Pattern binding and returned values are not lowered here. |
| `par l r` | `Epar [l; r]` / `.par [l, r]` | Exactly two children, recursively. Thread IDs follow the source traversal and are shifted by one to put `initial_tid` at 0. |

Distinct occurrences must resolve to the corresponding source UID entries without aliasing different occurrences in the UID map. `generate` checks action-ID uniqueness rather than trusting or simulating source map overwrite. The layout covers every emitted action ID and generates a contiguous, duplicate-free child-thread interval; the ordinary root is outside that interval. The action IDs themselves are supplied by the leaf lowering, not invented by the generator. Dependency candidates must use IDs of emitted leaves and match the desired `do_taint_e` contribution; they are explicit input, never inferred from the branch structure.

Other constructors (including `Ecase`, `Elet`, calls, `Ebound`, `Eunseq`, `End`, save/run, memory-operation expressions, runtime-only constructors, and parallel lists of other arities) have no `Body` lowering in this milestone. Inlining and its bounds, SSA, pure/typed payload evaluation, taint generation, globals and parameter allocation, return/VC/binding equations, memory witnesses and SMT remain external. The finite tree is the bound supplied to this pass, not a claimed bound on arbitrary source execution. The proofs compare Lean list membership with recursive `Present`, `Positive`, `ActiveAt`, and `Before` specifications and with the subsequent `po`/`asw` filters; they are not a mechanized OCaml equivalence or a list-order claim.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.CorePreexec.Thms \
  +tests.cerberus.BmcCorePreexec +tests.cerberus.BmcPreexecCat +tests.cerberus.BmcPreexec
bash scripts/check-layout.sh
```
