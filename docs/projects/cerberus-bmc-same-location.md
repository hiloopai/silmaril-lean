# Conditional `same_loc` correspondence for the pinned branch

`SameLocation` captures and checks the actual ordered equations in `MemoryModelCommon.same_loc_asserts` used by the [GenericModel CAT path](cerberus-bmc-memory-assertions.md). `Linked.readWrite` proves the location bit in **both orientations** for either read and any write, including the synthesized initial store, under explicit shared index/span premises. It does not select an RF source or identify upstream numerical addresses with Lean allocations.

## Observed pairs and stage

The opt-in observer reads each actual equation's left side, verifies the `same_loc` declaration by Z3 declaration identity, and obtains both action IDs by matching the argument ASTs to the event map. It does not infer pairs from row or relation positions. The existing memory exporter verifies each selected equation's actual AST identity in both the GenericModel list and returned `mem_bindings` queue before solver use. The sidecar keeps the ordered pair, GenericModel slot, memory-queue slot, and actual term for each equation; setup and BindLet stay separate. Its local sort, declaration and term references are independent of the other sidecars.

For this six-event run there are **36 ordered equations, including all six diagonals**. They occupy GenericModel slots `252–287` and memory-queue slots `254–289` (zero-based), immediately after the write-payload definitions. The covered rows are reads `2,5`, writes `0,1,3,4`; the initial store is `0`. There are no absent or unconstrained pairs **on this carrier**. Parsing a sidecar alone does not assume that: `link` checks the actual relative order, block slots, all endpoint identities, and coverage over the certified six rows. The pin's general `not_rel` false-tail path has no complement here, since every event is a read or a write. No equations are inferred for foreign event terms, other candidates, or other profiles.

## Exact formulas

The decoder checks the whole equation, including application arities, event constructor references, accessor names and signatures, datatype accessor parameters, Boolean shape and ordered comparison operands. It keeps the difference between address equality and comparisons of the integer index projected from an address. The shapes below are the RHS of `same_loc(a,b) = ...`, not interchangeable rewrites:

| Pair class | Equations | Checked RHS |
| --- | ---: | --- |
| read/read | 4 | `addr(a) = addr(b)` |
| write/write | 16 | `inside(a,b) ∨ inside(b,a)` |
| write/read | 8 | `inside(b,a)` |
| read/write | 8 | `inside(a,b)` |

`inside(r,w)` is the exact conjunction `index(addr(w)) ≤ index(addr(r))` and `index(addr(r)) ≤ index(addr_max(w))` in that order. The mixed classes use the same directed span test with the read and write roles in their respective positions; the left-hand sides still have distinct ordered event arguments. The classes and order follow pinned `backend/bmc/bmc_conc.ml:855–893`; `AddressSortPNVI` (`backend/bmc/bmc_sorts.ml:239–266,298–302`) supplies one address constructor containing an integer index and the inclusive index comparators. Raw pointer provenance is not an argument of this predicate. The checker joins event constructor names/signatures and event IDs with the checked memory capture, and checks the accessor signatures there as well. A replay from one invocation supplies the common capture provenance; local AST reference numbers are not cross-artifact identifiers.

## Semantic scope

`Holds` evaluates the decoded actual equations, not a substitute same-location relation. In the admitted Lean PNVI address interpretation, a valuation supplies the base and maximum address indices for each event and a Boolean location relation. `CommonSlot` requires a common base index `i` and per-event inclusive maximum `i + 3` (a four-byte span). It does **not** assume any location bits. `Linked.allSameLoc` proves every carrier bit is true under these premises by applying each actual checked equation, and `Linked.readWrite` gives the two mixed orientations used by RF. Regressions show both mixed orientations include the last byte and that moving a read past the last byte rejects a true relation bit. They also reject swapped manifests or equation endpoints, a strict comparator, foreign constructors, changed slots, and missing mixed or diagonal pairs.

The [pointer support slice](cerberus-bmc-pointer-support.md) checks the exact pointer BindLets and event spans. The [active-slot theorem](cerberus-bmc-active-slot.md) derives both endpoint footprints from satisfaction of that slice and uses `Linked.pairSameLoc` for the ordered consequence. Ordinary write payloads and full RF assertions (including the finite Event inventory) remain separate. This theorem is about the admitted Lean interpretation, not a verified translation of arbitrary upstream Z3 models, initial memory, or whole VCs. Same-model extraction follows after those steps.

## Replay

Apply `same-loc-v1.patch` after the [target-bounds overlay sequence](cerberus-bmc-target-bounds.md) in a disposable pinned checkout and build `make PROFILE=release cerberus-bmc`.

```sh
tools/cerberus-bmc/capture-typed-profile.sh --same-loc PATCHED_CHECKOUT NEW_OUTPUT_DIRECTORY
lake env lean --run tools/cerberus-bmc/CheckSkeletonCorrespondence.lean \
  OUT/typed.sexp OUT/skeleton.sexp OUT/provenance.sexp \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz \
  OUT/guard.sexp OUT/dependencies.sexp OUT/memory.sexp OUT/bounds.sexp OUT/same-loc.sexp
lake build --no-cache --wfail +tests.cerberus.BmcSameLocation
```

Patch SHA-256: `bd12c4b89a1911e5afc1cb72d6e8e4d76f9d09417cb274ffbfd30ed79ed412b4`. Fixture SHA-256: `11774e6efd1840ea738b10017d5a250917fd471aa6e8d90d152bd61131e3e350`. The previous seven wires and the display graph remain byte-identical on replay; no constraint comes from DOT.
