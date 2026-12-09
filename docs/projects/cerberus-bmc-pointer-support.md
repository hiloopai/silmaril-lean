# Pointer-origin support for the pinned global branch

The pointer-support sidecar traces every raw action pointer to the constructor already recorded for the synthesized initial write. It checks the actual `BmcBind` output and event address equations but does not itself check allocation validity or evaluate the terms. The [active-slot theorem](cerberus-bmc-active-slot.md) supplies the separate valuation interpretation.

## Actual producer slice

The observer uses the real `BmcBind.bind_file` list and its pointwise simplified `BindLet` queue (81 entries in this run). It finds unique constructed producers by AST equality of the left-hand pointer operand, descending only into conjunctions and implication consequents. It checks the RHS identity against the next value in the chain, including the prefix store producer's RHS against the raw row-0 pointer. It retains the complete original clause and the simplified clause at the **same original slot**, not a rewritten equality or the post-SAT alias truth. The opt-in run also checks AST identity and order of the simplified list actually appended by the `BindLet` solver add. This is distinct from `BindAssume`, implementation setup, memory queue, return bindings and VCs.

| Row or alias | BindLet slot | Pointer producer RHS | Required arm scope |
| --- | ---: | --- | --- |
| Initial store 0 | — | `ptr_pnvi(1, base_addr_1!138)` is the raw pointer | — |
| Prefix store 1 | 79 | The exact initial-store pointer AST | none |
| Global alias `?_483!71` | 80 | Prefix store pointer | none |
| Guard read 2 | 63 | Global alias | none |
| Yes store 3 | 37 | Global alias | decision (slot 42) |
| No store 4 | 22 | Global alias | negated decision (slot 42) |
| Result read 5 | 6 | Global alias | none |

The constructed arm producer is an implication with a conjunction containing *both* the pointer equality and a sibling payload equality. The queued yes producer is `¬decision ∨ (pointerEq ∧ payloadEq)` and the queued no producer is `decision ∨ (pointerEq ∧ payloadEq)`. The checker checks both whole trees, including the payload siblings, and joins decision identity to the checked guard sidecar. It does not yet interpret the siblings as `wval` facts. The two ordinary reads, prefix store, and global alias are unconditional in this slice.

## Event span and the remaining theorem

For each row the observer retains the actual equations selected from GenericModel Common and verifies their actual memory-queue AST identities. GenericModel slots `228–233` define `addr(event) = get_addr(rawPointer)`; `234–239` define `addr_max(event) = addr_pnvi(get_index_pnvi(get_addr(rawPointer)) + 3)`. Both spans are checked against the separate [memory capture](cerberus-bmc-memory-assertions.md), with the raw carrier and accessor declarations joined to the [ordered location capture](cerberus-bmc-same-location.md). Local AST reference numbers are not shared across wires: the checker matches full typed operand trees, event IDs and names, and original group and queue slots in the linked captures from the same invocation.

For **active** rows the separate valuation theorem interprets the queued clauses and both Common equations together, in one admitted PNVI valuation. It uses satisfaction of the selected queued `BindLet` terms and Common equations, constructor/address projection laws, and the same decision valuation as activity. For the yes/no store, the corresponding active-row premise is necessary to eliminate the other disjunct of the queued clause. No extra allocation equality is needed to relate the active pointers to the initial pointer: slot 79 already contains the same `ptr_pnvi(1, base_addr_1!138)` AST, and slot 80 and the downstream equalities complete the chain. The shared integer index would be `get_index_pnvi(base_addr_1!138)`, without choosing a number or identifying it with a Lean or Raw allocation address.

A single arbitrary satisfying valuation of this slice does **not** force `CommonSlot` on all six rows: the unselected arm's pointer equality is not forced by either arm clause, and its unconditional span equation is relative to its own pointer. The active-row theorem supplies only the endpoint footprints needed for active RF pairs. A total `CommonSlot` would require a further premise about the unselected pointer or a justified extension/normalization, not an assumption about the extracted model. No allocation bounds or PNVI provenance suffix are evaluated here; in particular `base + 3` is the inclusive **event** maximum, not the exclusive allocation bound `base + size`.

## Replay

Apply `pointer-support-v1.patch` after [`same-loc-v1.patch`](cerberus-bmc-same-location.md) in a disposable pinned overlay and build `make PROFILE=release cerberus-bmc`. Then:

```sh
tools/cerberus-bmc/capture-typed-profile.sh --pointer-support PATCHED_CHECKOUT NEW_OUTPUT_DIRECTORY
lake env lean --run tools/cerberus-bmc/CheckSkeletonCorrespondence.lean \
  OUT/typed.sexp OUT/skeleton.sexp OUT/provenance.sexp \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz \
  OUT/guard.sexp OUT/dependencies.sexp OUT/memory.sexp OUT/bounds.sexp OUT/same-loc.sexp OUT/pointer.sexp
lake build --no-cache --wfail +tests.cerberus.BmcPointerSupport
```

Patch SHA-256: `91940164db19d1dec30acee9f19fa94590ae2300fcbf2fa25a4d2017bcb771cd`. Fixture SHA-256: `a8f06c24e7bc689df3fd3c7197cceef2fa83840074b13fcb9882b0ccefefd1e5`.
