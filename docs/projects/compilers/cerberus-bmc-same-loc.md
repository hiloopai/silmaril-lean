# Cerberus BMC: evaluated same-location equations (C1)

[`SameLoc.Defs`](../../../Silmaril/Cerberus/Bmc/SameLoc/Defs.lean) and [`SameLoc.Thms`](../../../Silmaril/Cerberus/Bmc/SameLoc/Thms.lean) model the `same_loc_asserts` family of [`MemoryModelCommon.initialise`][init] at Cerberus `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. The input is a finite event carrier with evaluated address expressions, not a Core program or an SMT model.

## Address boundary

The pin sets [`g_bv = false` and `g_pnvi = true`][globals]. [`PointerSort` selects `PointerSortPNVI`][select]; the alternative concrete sort is commented out, not an alternate executable mode at this pin. In PNVI the [pointer datatype][ptr] carries provenance separately from the [single-constructor address datatype][addr]. The initialiser uses `getAddr`, not pointer equality, so full evaluated address equality is exactly equality of the mathematical integer index (`address_eq_iff`). Neither provenance nor an allocation ID is part of the equality or subset test. In particular the index is the value of the projected address, not an offset relative to a separately compared allocation. Lean's native [typed-pointer carrier](../../../Silmaril/Cerberus/NativeTypes/Defs.lean) distinguishes object allocation identity and offset before ABI representation; neither that offset alone nor equality of those pointers implements this BMC address comparison.

For a memory vertex, supply the exact evaluated `getAddr` and `getAddrMax` values in `Span.base` and `Span.max`. The [source forms the maximum][max] by asserting positive size and shifting the base by `size - 1`. The checker takes that result as input and neither recomputes nor validates it. [`PointerSortPNVI.addr_subset`][delegate] delegates to [`AddressSortPNVI.addr_subset`][subset]: `base.index ≤ point.index ≤ max.index`. In particular the upper bound is **inclusive**, not the strict upper bound of the allocation validity test immediately above it. The checker uses mathematical integer order and does not swap or normalize the bounds. This is not C pointer validity, points-to semantics, or a proof of allocator or `sizeof` correctness.

## Pairs and overlap

Use the full `initial_actions @ actions` carrier, with one vertex per unique source action ID and read/write kinds matching [`is_read` and `is_write`][kinds]. The source tests pair membership by [ordered endpoint IDs][find]. `covered_iff` identifies the union of the four filtered Cartesian products, so the false equation is imposed on exactly the pairs in the ID-based complement. Self-pairs are included. Fence, Kill, and Memop are neither reads nor writes here, irrespective of any pointer operands; their supplied spans are unused.

| Enabled case for `(a,b)` | Required `same_loc(a,b)` |
| --- | --- |
| read/read | full address equality of their bases |
| write/write | `b` contains `a`'s base **or** `a` contains `b`'s base |
| write/read | `a` contains `b`'s base |
| read/write | `b` contains `a`'s base |
| none | false |

A mixed pair always tests the **read base against the write bounds**; it does not test the read's extent, even with operands reversed. These rows are conjunctive obligations, not cases with priority. RMW is both read and write; for example an RMW spanning `[0,3]` and a load based at `2` require both false (unequal bases) and true (containment). Neither location bit succeeds, even though both extents can come from positive sizes. This is a regression of the evaluated constraints, not a claim that a specific C program reaches that snapshot. No alignment, typing, allocation, or disjointness assumption is used to rule out overlap. In particular [C compare-exchange emits a success-guarded RMW][cas]; the location equations range over all actions even when a guard evaluates to false. The checker has no guard input.

## Check and construction

`checkPair_iff` and `check_iff` prove agreement with the declarative equations pointwise and on the entire finite matrix. `build` proposes the disjunction of enabled right-hand sides and checks **all** equations before it returns the matrix. `build_eq_some_iff` proves that a matrix is returned exactly when it solves the equations; if applicable equations disagree, no matrix is returned. `checkWitness` checks the actual `BaseWitness.Witness.sameLoc` and kinds. `buildCandidate` derives those kinds from the existing candidate's events and replaces only its location matrix on success; it does not check RF, clocks, values, or CAT. The preexisting witness and RC11 entry points still accept caller inputs and do not implicitly run this step. For generic Preexec SMT metadata, [`PreexecSmt.Located`](cerberus-bmc-preexec-located.md) runs `build` over supplied spans and proves the resulting location facts for every witness it feeds.

To connect a source instance, supply the same unique IDs, matching action kinds, and matching evaluated address/max-address projections. A follow-up lowering could evaluate the pinned `get_addr` and shifted-max SMT terms under a common valuation and prove that those outputs populate `Span`; this change does not establish those premises from Core memory. There is no full solver equivalence or solver-backed reachability claim. WitnessSmt and Core generation are unchanged.

[Regressions](../../../tests/cerberus/BmcSameLoc.lean) cover both mixed orientations, inclusive end points, containment direction, RMW agreement and disagreement, and the false complement through the actual candidate/witness projection.

```sh
lake build --no-cache --wfail +tests.cerberus.BmcSameLoc \
  +tests.cerberus.BmcBaseWitness +tests.cerberus.BmcConcreteRC11 +tests.cerberus.BmcCat
bash scripts/check-layout.sh
```

[init]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L787-L892
[globals]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_globals.ml#L32-L42
[select]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L805-L815
[ptr]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L566-L616
[addr]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L239-L267
[max]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L68-L82
[delegate]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L687-L703
[subset]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L278-L302
[kinds]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_types.ml#L163-L169
[find]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L157-L173
[cas]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4781-L4810
