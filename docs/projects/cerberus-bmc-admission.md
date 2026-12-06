# One admitted enumerator valuation for the six-row branch

This is the writable-global lane, with comparison `17`. The optional `--admission` capture reads `GenericModel.extract_execution`'s own enumerator model before blocking. It checks the selected ASTs against their actual installed slots and takes ground observations without model completion, comparing those observations against completion. It does not change the solver request. Replay in a disposable overlay with the patches through `admission-v1.patch`; see [return binding](cerberus-bmc-return-join.md) for the earlier stages. Append `admission.sexp` after `return.sexp` in `CheckSkeletonCorrespondence`.

The receipt carries 213 slot references and 484 operand occurrences (442 observed, 42 unobserved). `Admission.certifiedTable` checks argument keys by evaluating their operands, and coalesces identical observations while rejecting conflicts (including observed/unobserved conflicts). The projection and return sidecars are checked against that table, not imported as overriding assignments. `NA` and the inactive null pointer are distinguished from missing values. The PNVI algebra represents the inactive null only for the address projection, using the model's observed `get_addr` result; it does not assert an ordinary pointer with matching provenance. Unobserved inactive arithmetic locals and sequence flags are explicit extension choices. They are not upstream readouts. Unused coordinates outside the slice are not certified.

| Hypothesis or join | Runtime source | Lean check | Status for the pinned receipt |
| --- | --- | --- | --- |
| Guard bindings and branch decision | Installed decision/support `BindLet`s | `agreesTypedSlots`, `GuardBinding.Semantics.checkHolds` | Checked; other BindLets are not covered merely because the receipt indexes them |
| Signed target bounds | Installed implementation slots 2 and 18 | `checkPremises`, `TargetBounds.Linked.forces` | Checked; not the rest of target setup |
| PNVI/addresses | Installed alias BindLets and Common base/max roots | `agreesTypedSlots`, `PointerSupport.Semantics.Holds` | Checked for the selected roots; no allocator or Raw address equivalence |
| Ordered location | 36 installed Common equations | `SameLocation.formula`, `SameLocation.Holds` via `Admission.sound` | Checked, including diagonals |
| Write operands | Installed write-producer BindLets and four Common `wval` roots | `WritePayload.Semantics.Holds` | Checked without declaring inactive payloads to be active |
| Exact RF | Common guard/type/`rval` and two full RF roots | `ExactRf.Semantics.Holds`, RF/CAT prefix check | Checked; selection derives `1→2` and `3→5` |
| Exact selected CAT | 54 installed roots and 15 builtin map references | `CatSource.Semantics.checkHolds` and `CatSource.Semantics.selected` | Checked for selected roots, not all CAT or later VCs |
| Projected graph and block | Actual action/relation readouts and block before rendering | `Projected.check` then `Admission.agreesGraph` | Checked against the same table, including negative matrix entries |
| Original return | Actual `BmcRet` constant, installed converter and row-5 binding/readouts | `ReturnJoin.satisfied`, `agreesReturnConstants`, `ReturnJoin.checkReadouts`, `Admission.sourceAndReturn` | Checked; theorem derives `specified_Int 23` from the binding and selection |
| Raw initialization and chosen schedule | Separate local initializer and verified operational branch | `TypedBranch.Initialized.Prepared.compare` (see the [pinned coverage map](cerberus-bmc-branch-coverage.md)) | Checked for the pinned comparison by composition, not discharged by a solver valuation alone |
| Enumeration coverage | Enumerator block and residual status | Existing history receipt | No coverage theorem; residual UNSAT is a status |

`Admission.sound` turns the Boolean checks into the selected semantic premises. `Admission.sourceAndReturn` composes them with the existing typed links in the same valuation; the CLI constructs those links. `BmcAdmission` changes CAT `hb(1,2)` without changing the original return readout or projected graph; admission rejects it. The regression also tests missing/reclassified CAT cells and conflicting return/table observations. The Lean checks do not certify that the overlay emitted the receipt or prove Z3's result for the whole queue.

Fixture SHA-256: `ab186d0c8577c0ab557dec163c6864bd397b2760874277d62f50c493cf129c28`. Overlay patch SHA-256: `75be153b84896e48086afb20162cab850033554f068090e75be4bac48647d69b`.
