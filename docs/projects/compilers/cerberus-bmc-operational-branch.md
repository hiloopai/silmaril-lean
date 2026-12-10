# Selected global branch: Raw operational foundation

This increment starts at the [checked typed branch](cerberus-bmc-typed-branch.md). `TypedBranch.Capture.erase` erases only the pure expression type payloads, retaining both alternatives of `Eif`, `Ecase`, and `End`, the `Eunseq` operands, memory operands, polarities, annotations, and the saved label. It rejects unsupported constructors. `Erased.sourceSites` ties the erased effect scan to the four selected typed paths (including the negative store in the other arm). `Erased.entry` binds the selected global key to the supplied allocated pointer and uses the saved-label map computed from the actual body, as Raw Core procedure entry does.

The runtime remains separate from the typed projection. At the captured object-conversion key, `ConvInt.isConvInt` looks up the actual runtime declaration and validates the representable signed path and its representability predicate. `objectInt_eval` and `objectInt_reaches` prove the identity law on `IsInt` operands using that declaration, ordinary argument evaluation and Raw dynamics. The stores and return use the existing checked loaded conversion law, `specifiedInt_reaches`. `isConvLoadedIntUsing` checks that the runtime loaded conversion's specified case calls the same object-conversion key. These checks do not import or characterize the runtime as a whole, and the conversion theorems do not cover unrepresentable or unspecified inputs.

`loadReady` requires the existing `InitializedInt.Holds` footprint: an aligned `allocated id addr` with live, writable, non-atomic four-byte storage, in-range signed bytes and no pointer-byte overlay. It proves the actual memory request at already-evaluated signed load operands, including the specified result and the `lastUsed` update. `negativeStoreReady` additionally requires the selected value to be in range and the lifted action to be at the primitive application with its exclusion token. It proves the ordinary Raw store request, tagged access and updated initialized footprint. It does not prove the lifted application was reached. For a bounded witness, `Branch.Shape.sequentialValues` links the guard and return payloads when RF explicitly selects the prefix store and the taken store respectively; it does not infer these two RF choices for all bounded witnesses.

## Opt-in replay

From the repository root:

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Thms \
  +Silmaril.Compiler.Core.Verified.ConvInt.Thms +tests.cerberus.BmcGlobalBranch
lake env lean -DwarningAsError=true -DautoImplicit=false --run \
  tools/cerberus-bmc/CheckOperationalBranch.lean \
  tests/cerberus/fixtures/global-reader-branch-typed-v1.sexp \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz
```

The runtime document is the existing pinned `cast-narrow` capture, SHA-256 `18880c4e09f3e81dbcd4931d0022c5fbd612e4e53bb5079d08d2321e4a9e90f4`. The driver checks the document pin and both runtime conversions. It runs the erased typed initializer from the same local seed as the singleton replay (`nextId=6`, `lastAddress=109`), checks `Create; Store` and the live initialized footprint at the returned pointer, then runs the erased reader in that actual ending memory. The first run observes `Load; guard true; Store; Load` and returns `23`. The second changes only the initializer literal (from `17` to `18`), not the reader, observes `Load; guard false; Store; Load`, and returns `31`. The decision is observed at Raw's `effectIf` frame, not inferred from the final integer. Both final footprints are checked. This replay is not a theorem for arbitrary admitted inputs or policies.

## Remaining proof boundary

The next proof must compose these steps from the selected erased entry, including the actual nested unsequenced operand evaluation and diagnostic updates, to the Boolean decision, negative-store lift, selected write site, and final load/return. It must show that no transition executes the other store, not just that both paths survive erasure. Until that proof, the verified primitive steps, static paths, concrete replay, and conditional RF payload relation are separate claims. No upstream startup, allocator identity, unspecified behavior, solver UNSAT adequacy or execution-enumeration parity is asserted.
