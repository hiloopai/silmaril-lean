# RustBelt lifetime-indexed owned payload

This increment adds an owned-side interpretation for the payload used by
[#7416](https://github.com/hiloopai/silmaril-lean/pull/7416), while keeping the
open-layout bridge from [#7700](https://github.com/hiloopai/silmaril-lean/pull/7700)
unchanged.

`EnvRelation` records an ambient `SignatureType` representation, the resolved
short lifetime and the resolved long lifetime. `sourceCore` and `targetCore`
are products whose second field is respectively
`.shared long (.layout .integer)` and `.shared short (.layout .integer)`.
The interpretation theorems identify both open payloads with these owned
CoreType interpretations. The width theorem and `source_target_contents_width`
preserve the evaluated resource width. `source_target_core_subtype` uses the
owned `CoreSubtype.shared` and product rules with an explicit lifetime
inclusion. `payload_owned_extract` constructs the corresponding owned
`ExtractInputs` witness with the callable and retained frame. The actual-result
cleanup shape is checked by `payload_result_delete` against
`Contents.ofCore targetCore`.

The relation deliberately requires the ambient open type to be represented by
`SignatureType`. This is the owned model's exact seam. A general `Ty.var`
environment does not itself provide a `SignatureType` witness, and the current
`ExtractInputs` bridge cannot manufacture one. The existing `CoreType` model
does retain shared lifetime indices, so the limitation is the open-to-owned
environment and signature conversion. The combined #7645/#7653 call proof is
not changed until that conversion is available.

The public `concreteEnv` witness closes the six slots of the frozen scope with
an ambient `.layout .integer`, distinct singleton lifetimes for `short` and
`long`, and inert literal values for the value slots. `concrete_env_relation`,
`concrete_source_interp`, and `concrete_target_interp` check that this witness
really identifies both open payload interpretations with `sourceCore` and
`targetCore`. The rule-specific obstruction is
`concrete_payload_transport_obstruction`. It proves that the source product
cannot satisfy `OpenOwnedLayout` at the unit-sum shape required by the current
`BoxFrameShape`/`ExtractInputs` bridge. The product/shared payload remains
represented faithfully by `CoreType`, so this obstruction does not reject the
owned representation itself.

The implementation is in
[`Payload.lean`](../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Derivation/Owned/CombinedCallDelete/Payload.lean),
its proof is in
[`OwnedDerivationPayload.lean`](../../../Silmaril/Proofs/Semantics/Rust/RustBelt/CPS/Typing/OwnedDerivationPayload.lean),
and the public declarations are re-exported by
[`CombinedCallDelete/Thms.lean`](../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Derivation/Owned/CombinedCallDelete/Thms.lean).

The owned `CoreType` representation and its semantic conversion lemmas are in
[`Owned/Defs.lean`](../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Derivation/Owned/Defs.lean)
and [`OwnedDerivation.lean`](../../../Silmaril/Proofs/Semantics/Rust/RustBelt/CPS/Typing/OwnedDerivation.lean).
The open payload and layout extraction are in
[`OwnerConversion/Example/Defs.lean`](../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Derivation/OpenSort/Judgment/Layout/OwnerConversion/Example/Defs.lean)
and [#7700](https://github.com/hiloopai/silmaril-lean/pull/7700).

The current path-based seam is `PathOwnedRelation` and
`path_owned_context_interp`. It keeps the callable, the one-cell owning
integer at the unrelated path, and the boxed source contents in the actual
resource order. `RoleValues` pins the callee, argument, receiver and unrelated
values, while `roleEnvironment` closes the named owned context. The relation
requires explicit callable, frame, source ownership, path-role and named-close
equalities. It makes no alias-freedom claim. A subsequent transport still
needs a rule connecting this interpreted context equality to `ExtractInputs`
and the open `LayoutExtract` subtype witness. The remaining gap is this
context/rule conversion, not a claim that general `CoreType` representations
are impossible.

`path_owned_layout_extract_semantic` now consumes the existing #7416
`LayoutExtract` certificate through its semantic projection. This is the
strongest checked bridge currently available. Its selected input remains the
specialized `site.inputs signature` context, while the preserved source input
and residual frame are related by `path_owned_context_interp`. The final
conversion of that selected path context to the named target slot, followed by
the supported `ContextIncl.slot`/`ContinuationSlotIncl` CoreSubtype step, is
still open because the current owned extraction rules do not expose a generic
path-to-name substitution theorem.

`selectedPayloadScheme` is a separate one-lifetime owned scheme. Its ambient
type is mapped through `LifetimeRef.fixed`, its shared field uses the single
bound lifetime in both argument and result, and the concrete theorem
`selected_payload_scheme_instantiate` checks selection `#v[short']` against the
short/short `payloadSignature` for the representable integer ambient. This is
a selected-call alignment witness. It does not assert equivalence with the
mixed long/short callable or a whole-function subtype.
