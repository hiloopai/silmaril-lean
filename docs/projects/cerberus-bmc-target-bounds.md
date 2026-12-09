# Checked signed-`int` target setup for the pinned branch

`TargetBounds.Linked.forces` proves that satisfaction of the two captured setup equations fixes the valuation's `ivmin` and `ivmax` to the checked `Branch.Shape` bounds. `Linked.agrees` uses those equations in place of the former external bound premises of the six-row activity theorem. This is a theorem over valuations of the admitted Lean evaluator, not a proof that arbitrary Z3 models or target profiles translate into them. The requested specified primitive read and its admitted range still must be supplied.

## Source and identity

The observer runs in `initialise_solver` immediately after `Solver.add solver ImplFunctions.all_asserts` and before adding binary-exponentiation axioms, BindLet, the memory queue, or any solver check. It uses `Solver.get_assertions` on both sides of the add and requires the post-add assertion list to be exactly the old list followed by the submitted terms, by Z3 AST identity. It does not ask for a model. The captured snapshot has zero previous assertions and 60 installed setup assertions. The selected terms are the actual equalities at zero-based slots 2 and 18; no claim about satisfaction of the other 58 terms is needed by the Lean theorem.

In pinned `backend/bmc/bmc_common.ml:405–527`, the observer looks up **`Ctype.Signed Ctype.Int_`** in both typed implementation maps and locates the unique direct equalities by that AST on the LHS, not by the RHS numerals or position. The implementation reports four bytes, 32 precision bits, and two's complement. `integer_range` constructs `-2^31` and `2^31-1`. The wire records the actual selected equality ASTs and the exact name/arity/sort of their nullary integer declarations. The getter of this type's bounds for RF uses the same signed map key (`assert_initial_range`, `:533–544`).

Lean checks the pinned setup stage, target, slots and exact terms, and checks that the typed shape's observed bytes and bounds match. The join across files is a checked **signature/name join**: the decision profile tests those exact `(const name int)` occurrences, and the memory checker now requires the two RF range operands to be the corresponding uninterpreted, nullary integer declarations with no parameters. The same-invocation replay supplies artifact provenance; the checker does not infer a global Z3 AST ID across independently serialized tables. `Linked.forces` interprets the actual selected equality terms and derives both bindings and that `0` and `1` are in range. A copied numeral with a different name, a same-name RF declaration with a different signature, a different checked shape range, or a displaced setup slot is rejected.

## Replay

Apply `target-bounds-v1.patch` after the [memory overlay sequence](cerberus-bmc-memory-assertions.md) in a disposable pinned checkout. Build `make PROFILE=release cerberus-bmc` and rerun:

```sh
tools/cerberus-bmc/capture-typed-profile.sh --bounds PATCHED_CHECKOUT NEW_OUTPUT_DIRECTORY
lake env lean --run tools/cerberus-bmc/CheckSkeletonCorrespondence.lean \
  OUT/typed.sexp OUT/skeleton.sexp OUT/provenance.sexp \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz \
  OUT/guard.sexp OUT/dependencies.sexp OUT/memory.sexp OUT/bounds.sexp
lake build --no-cache --wfail +tests.cerberus.BmcTargetBounds
```

Patch SHA-256: `615116587c20bc875bd098b4215a84cbaf7077e7c9bbc0d7bd73278b06cb1ac4`. Setup fixture SHA-256: `6fad9cc6abd91fce9ac5c9bdad1055463ade8253776d1b459105706c663ebd1e`. Both replays reproduce all seven captures and preserve the prior display graph. No previous wire is extended.

## Separate capture and semantic obligations for RF

- **Location definitions belong to the memory queue.** In `bmc_conc.ml:855–893` the exact `same_loc` equations differ by event category: read/read uses equality of event addresses, write/write uses either base in the other's inclusive span, and each read/write direction tests the read address in the write span. `AddressSortPNVI.addr_subset` (`bmc_sorts.ml:298–302`) tests inclusive **indices**; raw pointer provenance is not part of that predicate. The [location sidecar](cerberus-bmc-same-location.md) now captures all 36 equations with both event IDs and original queue slots and derives the carrier bits from common-index/span premises, not pointer equality or numerical address identification across implementations.
- **Pointer origins and ordinary stored values need their own support.** Inspect the exact raw pointer and payload operands from each action; follow the named LHSs from `BmcBind` (`bmc_incremental.ml:2236–2568`), preserving implications and both constructed and simplified terms in the same `BindLet` slots (`bmc.ml:150–174`). `bind_create_helper` emits the allocation min/max BindLets (`bmc_incremental.ml:2369–2389`); its maximum is base index **plus size**, unlike the event's inclusive maximum (`base + size - 1`). `bind_action` binds the ordinary store's value, while the pointer comes through its surrounding bindings. Treat allocation generation/PNVI assertions in `mem_bindings` separately if needed to connect the initial allocation to those terms. A useful intermediate theorem may explicitly assume that these operands denote the selected slot with a common upstream base/index and admitted span, and that each *selected ordinary store* denotes its specified signed payload. Such premises are not implied by range satisfaction, and must not set `same_loc` or `rf` to their desired values. The synthesized initial write remains unspecified, not an ordinary specified store.
- **Interpret the exact RF clauses, not a replacement formula.** `MemoryAssertions.check` currently recognizes attachments and some heads and operands. A semantic theorem must also validate the actual finite Event enumeration inventory; both read and source guard applications; the correct read-index minus selected-write base-index subtraction and indexed payload operation (`Loaded.get_ith_in_loaded`, `bmc_sorts.ml:1350`); both unspecified tests, the specified tester and actual `get_Int` operands; and the bound/result branches of the value `ite`. Prove the branch evaluation from checked premises (or model the required accessor/array interpretations explicitly). An unspecified source allows a specified in-range read; it does not equate the read with the prefix or arm payload. Excluding that source for the admitted operational witness needs separate RF/CAT reasoning.

The target setup increment alone does not certify those assertions, address or payload identity, memory/RF correspondence, or whole upstream VC parity. Same-model result extraction remains afterward, at the enumeration-model boundary before blocking and rendering.
