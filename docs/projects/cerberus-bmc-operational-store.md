# Selected store in the typed writable-global branch

`GlobalBranch.Store.selectArm` checks a selected arm of the actual erased body. It retains the equation to that subtree, keeps the original weak and strong binders, annotation slots, bound and operand arena, and checks the signed non-atomic store, both loaded conversion calls at the linked key, and the discarded assignment result. The global lookup is checked not to be shadowed by the condition or test. The literal equals the typed reader's selected assignment literal. The pinned regression checks both arm selectors, including the inactive arm.

`CheckedArm.occurrence` supplies the exact negative action expression at the selected typed reader path, not an occurrence inferred from the string `Store`. `CheckedArm.tracesStore` gives an explicit split in the actual Raw LTS derivation:

1. From actual procedure entry, a `MemoryTrace.Run` whose entire memory-label subsequence is `["Load"]` ends at the selected store's commit state.
2. A single Raw `Store` transition from that state commits the selected address. `ArmCommit` identifies its continuation including the exclusion-tagged four-byte write access and the independently evaluated assignment result. The proof constructs the lift from the selected syntax, evaluates the signed operands, and uses `InitializedInt.store` for the committed payload.
3. A `MemoryTrace.Run` with no further memory labels finishes the lifted arena and discards the assignment result. It ends with the original post-branch stack and with the writable signed slot holding the selected literal.

This excludes execution of the other arm's store on the constructed trace through completion of the chosen arm. The theorem is conditional on specified initialized memory, admitted signed comparison and store payload, and the actual linked runtime checks. It covers either decision of the signed comparison, not all schedules. The [entry-to-return proof](cerberus-bmc-operational-return.md) uses `SelectedPrefix.afterArm` and this written footprint for the final positive load and saved-label return. The separate [staged witness bridge](cerberus-bmc-initialized-branch.md) proves both RF sources for accepted witnesses of this shape.

The opt-in replay retains the typed capture and runtime pins from the [operational foundation](cerberus-bmc-operational-branch.md). It observes both complete `Load; Store; Load` runs, but that observation is not used to prove the store split or a final-load theorem.
