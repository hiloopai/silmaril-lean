# Cerberus BMC: static metadata from Core actions

[`CoreActionMetadata.generate`](../../../Silmaril/Cerberus/Bmc/CoreActionMetadata/Defs.lean) uses the [strict scoped-body adapter](cerberus-bmc-scoped-body.md) but takes only an occurrence-ID lookup in place of caller-supplied leaf metadata. It derives a diagnostic label and `ConcreteRC11.Form` from each actual Core leaf. The table includes inactive arms; it is checked against the generated action list by `(ID, polarity)` in vertex order. Missing IDs, duplicates, unsupported action or operand shapes, failed scoped checks and alignment disagreements reject generation. Existing adapter entry points are unchanged.

The [deterministic occurrence-ID entry point](cerberus-bmc-core-occurrence-ids.md) also removes the supplied ID lookup, using procedure-local paths and preserving exact static table alignment.

The separate [store-value bridge](cerberus-bmc-core-store-value.md) closes one payload gap: concrete specified signed-integer store RHSs that are literals or bound symbols. It still requires the concrete environment at the action occurrence and leaves pointer/address evaluation, reads, target sorts and witness fact construction outside the bridge.

## Pinned static slice

In [Cerberus `b3e11ea3`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a), [`z3_action`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1527-L1550) accepts `Load0` and `Store0` with a literal C type and a symbolic pointer operand. [`Fence0`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1615-L1617) just carries its C order. The intermediate converter emits one [load or store](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4770-L4779) or one [fence](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4812-L4814), with the passed polarity and an initially true guard. [The action pass](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4881-L4883) takes that polarity from `Paction`. The new bridge derives the static discriminant and order underlying the source's [metadata accessors](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_types.ml#L127-L176), not the evaluated payloads.

- The classifier checks the literal-type and symbol-pointer shapes for loads and stores, not their types, pointer bindings, or the store value. The source ignores the store's locking flag for this conversion. Successful source translation still requires the caller's well-typed/normalized operands, the **single flattened sort for loads**, and successful store-value translation and flattening for stores. This bridge neither computes sorts nor asserts those premises.
- All seven C `MemoryOrder` tags are carried verbatim into `ConcreteRC11.Order` (including `consume` and `NA`). This is not a check of C per-operation order legality. Linux action variants, RMWs, compare-exchange, allocation/kill, and all other actions are outside this bridge. A `Form` already supplies the read/write kinds and fence classification; the bridge does not duplicate them.
- Occurrence IDs are supplied, not allocated. `Generated.candidate` inserts the generated forms into the existing `ConcreteRC11.Candidate` on the same vertex space. Thread tags, location matrix, evaluated `BaseWitness.ValueFacts`, RF choices and clocks are passed through unchanged. Existing [`SameLoc`](cerberus-bmc-same-loc.md) can use supplied evaluated spans against that candidate; this bridge does not compute addresses, values, locations, order/coherence, or taint. It performs no witness or CAT validity check and invokes no SMT.

[`classify_iff`](../../../Silmaril/Cerberus/Bmc/CoreActionMetadata/Thms.lean) characterizes every accepted action by the declarative singleton rules. `generate_sound` ties the generated table to actual occurrences, their supplied IDs and those rules, and to the successful standard scoped lowering. `Generated.entry_signature` certifies the identity and polarity of each vertex lookup. These are static Lean correspondences, not a proof of equivalence to arbitrary pinned `z3_action` evaluation.

The [heterogeneous regression](../../../tests/cerberus/BmcCoreActionMetadata.lean) passes acquire load, release store and SC fence occurrences through generation, tests ID/polarity alignment and the read/write/fence sets, preserves supplied facts, and checks activity on both arms and malformed input rejection. These fixture facts are not a claimed valid witness.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms \
  +tests.cerberus.BmcCoreActionMetadata +tests.cerberus.BmcConcreteSelection \
  +tests.cerberus.BmcConcreteRC11
bash scripts/check-layout.sh
```
