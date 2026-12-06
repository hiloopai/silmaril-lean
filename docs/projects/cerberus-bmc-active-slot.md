# Active-row PNVI slot for the pinned branch

`PointerSupport.Semantics` interprets the [checked pointer producers and Common event equations](cerberus-bmc-pointer-support.md). It proves the shared index and four-byte inclusive span for each **active** row, and an ordered `same_loc` consequence for any two active endpoints. The result is intended for read-from reasoning; it does not yet interpret any RF clause or choose a source.

## One valuation, actual installed terms

The admitted Lean address sort is one integer index. A PNVI pointer is a provenance integer paired with such an address; `ptr_pnvi`, `get_addr`, `addr_pnvi` and `get_index_pnvi` have their constructor/projection meanings. The valuation extends the existing guard valuation with named pointers, symbolic addresses and the event base/max/`same_loc` functions. The decoded arm Boolean reads the named decision **in that same guard valuation**. The payload conjuncts read its loaded-value assignments as well.

`Semantics.attach` first checks the structural pointer link, then checks the exact selected installed slot and both Common equations for every role, and uses the provenance bijection to align the pinned event IDs with the typed roles. `Semantics.Holds` directly walks the capture-local AST references of the **simplified BindLet queue** and the base/max equations, with the real signatures checked by the link. The proof shows this interpretation agrees with the full exact patterns, including the `or`, `and`, and loaded-`Int` equality of both arm clauses. The proof projects the pointer equality only *after* evaluating the full installed clause under its decision. Missing or unsupported terms do not satisfy the slice. Constructed solutions are retained as capture evidence but are not satisfaction premises.

`observedActive` uses the exact raw guard trees and the existing activity evaluator to join the active endpoints to the same decision assignment. `Attributed.footprint` then propagates the selected pointer along the checked aliases to the index of `base_addr_1!138`. The Common equations set the active event's base to that index and the inclusive maximum to that index plus three. `Attributed.activeSameLoc` applies the actual ordered location equation to just those two endpoint footprints. `Attributed.typedSameLoc` additionally uses the prior signed setup and guard lemmas to take the **typed** activity bits as premises, conditional on satisfaction of those slices and a specified in-range primitive guard read.

`SameLocation.Linked.pairSameLoc` uses only the two endpoint premises; the original `allSameLoc` and `readWrite` with total `CommonSlot` retain their claims. No total `CommonSlot` follows from the guarded support: the unselected pointer's own event span is constrained, but does not have to start at the selected index.

## Controls and limits

`BmcActiveSlot` checks the actual linked artifacts using two toy satisfying valuations (guard values 17 and 18), not extracted Z3 models. Each satisfies the captured pointer support, both setup/guard slices, and all 36 location equations. Each has 25 true ordered active pairs and a different inactive pointer, with false read/inactive-store bits in both orientations. Setting such a bit to true contradicts the corresponding equation. Changing only the active payload sibling while keeping the pointer correct fails the installed slice in both outcomes.

The index is symbolic and there is no numeric address identification with Raw. Allocation/PNVI validity, the exclusive allocation maximum, arbitrary Z3 valuation transport, ordinary-store `wval`, exact RF, and same-model execution readout remain out of scope. No new upstream patch or wire is needed.
