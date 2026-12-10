# Span-checked location facts for Preexec SMT metadata

[`PreexecSmt.Located.metadata`](../../../Silmaril/Cerberus/Bmc/PreexecSmt/Located/Defs.lean) builds the [`PreexecSmt.Metadata`](cerberus-bmc-preexec-smt.md) of a supplied `Preexecution σ` from supplied events, evaluated address spans and value facts. It keeps the events and value facts unchanged. The location matrix comes from [`SameLoc.build`](cerberus-bmc-same-loc.md) over the events' own kinds (`(event a).form.kind`), which are the kinds the base witness checker consumes. It is not a caller-supplied matrix.

The [theorems](../../../Silmaril/Cerberus/Bmc/PreexecSmt/Located/Thms.lean) are generic over the carrier, valuation type and inputs:

- `metadata_eq_some_iff`: the result is `some m` exactly when `m.event` and `m.value` are the supplied ones and `m.sameLoc` satisfies `SameLoc.Equations` at every ordered pair for those kinds and spans.
- `metadata_eq_none_iff`: the result is `none` exactly when no matrix satisfies those equations, for example two RMWs with overlapping spans and distinct bases.
- `checkWitness_candidate` and `checkWitness_fixed`: on success, `SameLoc.checkWitness` holds for `(m.candidate w).witness`, and for `((m.fixed v).witness w)` at every valuation, for all RF choices and clocks `w`.
- `script_sat_iff`: given success and `m.checkPartition = true`, this composes the above with the existing expanded `PreexecSmt.script_sat_iff`. The script is satisfiable exactly when some choices give a checked `ConcreteRC11.run` report with `consistent = true` whose witness also passes `SameLoc.checkWitness`. UB is not a rejection.

The spans, event kinds and value facts are inputs. Nothing here evaluates `getAddr`/`getAddrMax` from Core memory, checks the spans against a source execution, or derives the value facts. The [address boundary](cerberus-bmc-same-loc.md#address-boundary) assumptions of `SameLoc` still apply. No solver, native, or raw-address behaviour changes, and existing shape-specific callers that already use `SameLoc.build` are unchanged.

The [regression](../../../Silmaril/Cerberus/Bmc/PreexecSmt/Located/Tests.lean) reuses the two-action fixture of `PreexecSmt.Tests` (write at ID 41, guarded read at ID 92), now with spans:

- The read at 101 inside the written span `[100, 103]` yields the all-true matrix of the original fixture, and the script is satisfiable through `script_sat_iff`.
- The read at 200 still succeeds, but any result is false in both directions between the read and the write.
- Two RMWs with spans `[100, 103]` and `[101, 101]` fail, and no matrix satisfies their equations.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.PreexecSmt.Located.Tests \
  +Silmaril.Cerberus.Bmc.PreexecSmt.Located.Audits +Silmaril.Cerberus.Bmc.PreexecSmt.Tests
bash scripts/check-layout.sh
```
