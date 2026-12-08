module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclSection.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.ProducerDetached.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.ModuleDecl

public section

/-! # The module verdict over the declarative type and declaration sections

`CompleteTry.checkModule_ok_iff_bodyB_noHint` characterizes the production module verdict
`checkModule` by the proposal gate, `BodyB`-typed bodies (`CodeTypedB`) and two executable
conditions, `checkTypes` and `checkDecls`. Here those two are replaced by their declarative
judgements: `TypeSectionOkD` (`TypeSectionDecl`, `checkTypes_ok_iff_decl`: the type section
with no Boolean subtyping inside) and `DeclsOk`
(`DeclSection`, `checkDecls_ok_iff`, which needs the type section to pass; both sides of the
equivalence provide it).

The hypothesis on the payload's bodies is explicit, one form per statement:

| Statement | Hypothesis |
| --- | --- |
| `checkModule_ok_iff_decl_noHint` | every body is hint-free (`isHintedNode` on `preorderList`) |
| `checkModule_ok_iff_decl_detached` | every body is a detached body (`(detachHints b).1`) |
| `checkModule_eraseMetadata_ok_iff_decl` | none: the payload is `m.eraseMetadata` |
| `checkModule_ok_iff_decl_of_checkMetadata` | `checkMetadata o = .ok ()`, for the payload of `o` |
| `checkModule_ok_iff_decl_of_resolve` | `Resolve.module_ opts m0 = .ok o`, for the payload of `o` |

Each is the corresponding `CompleteTry`/`HintFree` statement with the two sections rewritten,
and holds for every module under its hypothesis; there is no further fragment condition, no
fuel and no size bound. The remaining leaves are those of the judgements themselves
(`TypeSectionDecl.Defs`, `DeclSection.Defs`), and `CodeTypedB` is unchanged. Inside
`TypeSectionOkD`, `E.eqv` is still the production canonical-class test.

The resolver form takes `ProducerDetached.resolve_payload_detached` (the text resolver's
payload bodies are detached) as given. The binary decoder's form,
`checkModule_ok_iff_decl_of_decode`, is in the sibling header `ModuleDeclDecode.Thms`, so
that importing this header does not bring the decoder's `Silmaril.Wasm` names into scope.
Neither producer form claims anything about metadata acceptance or decoding completeness.
Proofs in `Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.ModuleDecl`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **The module verdict, declaratively**, for hint-free bodies. -/
theorem checkModule_ok_iff_decl_noHint {m : Module} {cd : Bool}
    (hh : ∀ c ∈ m.code, ∀ j ∈ preorderList c.body, isHintedNode j = false) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      TypeSectionOkD m.types ∧ DeclsOk m (moduleCtx m cd) ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.ModuleDecl.checkModule_ok_iff_decl_noHint hh

/-- The same, when every body is a detached body. -/
theorem checkModule_ok_iff_decl_detached {m : Module} {cd : Bool}
    (hd : ∀ c ∈ m.code, ∃ b, c.body = (detachHints b).1) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      TypeSectionOkD m.types ∧ DeclsOk m (moduleCtx m cd) ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.ModuleDecl.checkModule_ok_iff_decl_detached hd

/-- The same, for the metadata-erased payload of any module. -/
theorem checkModule_eraseMetadata_ok_iff_decl (m : Module) (cd : Bool) :
    checkModule m.eraseMetadata cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.eraseMetadata.proposals) ∧
      TypeSectionOkD m.eraseMetadata.types ∧
      DeclsOk m.eraseMetadata (moduleCtx m.eraseMetadata cd) ∧
      ∀ p ∈ m.eraseMetadata.code.zipIdx, CodeTypedB m.eraseMetadata cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.ModuleDecl.checkModule_eraseMetadata_ok_iff_decl m cd

/-- The same, for the payload of an output whose metadata `checkMetadata` accepts. -/
theorem checkModule_ok_iff_decl_of_checkMetadata {o : Output} {cd : Bool}
    (hm : checkMetadata o = .ok ()) :
    checkModule o.payload cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ o.payload.proposals) ∧
      TypeSectionOkD o.payload.types ∧ DeclsOk o.payload (moduleCtx o.payload cd) ∧
      ∀ p ∈ o.payload.code.zipIdx, CodeTypedB o.payload cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.ModuleDecl.checkModule_ok_iff_decl_of_checkMetadata hm

/-- The same, for the payload of any output of the text resolver (`Resolve.module_`), whose
bodies are detached (`resolve_payload_detached`). -/
theorem checkModule_ok_iff_decl_of_resolve {opts : Resolve.Options} {m0 : Target.Text.Module}
    {o : Output} {cd : Bool} (h : Resolve.module_ opts m0 = .ok o) :
    checkModule o.payload cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ o.payload.proposals) ∧
      TypeSectionOkD o.payload.types ∧ DeclsOk o.payload (moduleCtx o.payload cd) ∧
      ∀ p ∈ o.payload.code.zipIdx, CodeTypedB o.payload cd p :=
  checkModule_ok_iff_decl_detached (resolve_payload_detached h)

end Silmaril.Wasm.Wax.Full.Validate
