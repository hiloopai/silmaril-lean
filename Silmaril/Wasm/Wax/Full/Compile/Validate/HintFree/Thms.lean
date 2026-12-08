module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Join.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.HintFree

public section

/-! # The module equivalence for detached payloads

`CompleteTry`'s `checkModule_ok_iff_bodyB_noHint` needs hint-free bodies. Payload bodies
are produced by `detachHints`, which moves every `hinted` wrapper into the code metadata:
the text resolver (`Text.Resolve.Module`) and the binary decoder (`Binary.Decode.Module`)
both store `(detachHints b).1` as the body. Here:

* `detachHints_noHint`, `eraseHints_noHint`: those bodies are hint-free.
* `checkModule_ok_iff_bodyB_detached`: the module equivalence when every body is a
  detached body.
* `checkModule_eraseMetadata_ok_iff`: the equivalence for the metadata-erased payload
  `m.eraseMetadata` of **any** module, with no hypothesis.
* `checkModule_ok_iff_bodyB_of_checkMetadata`: the equivalence for the payload of any
  output whose metadata `checkMetadata` accepts; `checkMetadata` rejects hinted payload
  bodies (`payload_noHint_of_checkMetadata`). This is the form for checked outputs
  (`checkOutput`, `Compose`).

`checkTypes` and `checkDecls` stay executable conditions on the right. **Not proved here:**
that the resolver's and decoder's outputs satisfy the hypothesis of
`checkModule_ok_iff_bodyB_detached`; that needs a statement about those programs. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- A detached body is hint-free. -/
theorem detachHints_noHint (b : List BInstr) :
    ∀ j ∈ preorderList (detachHints b).1, isHintedNode j = false :=
  Proofs.Wasm.Wax.Full.Compile.Validate.detachHints_noHint b

/-- An erased body is hint-free. -/
theorem eraseHints_noHint (b : List BInstr) :
    ∀ j ∈ preorderList (eraseHints b), isHintedNode j = false :=
  Proofs.Wasm.Wax.Full.Compile.Validate.eraseHints_noHint b

/-- **The module verdict, characterized by `BodyB`**, when every body is a detached body. -/
theorem checkModule_ok_iff_bodyB_detached {m : Module} {cd : Bool}
    (hd : ∀ c ∈ m.code, ∃ b, c.body = (detachHints b).1) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyB_detached hd

/-- **The verdict of the metadata-erased payload**, characterized by `BodyB`. -/
theorem checkModule_eraseMetadata_ok_iff (m : Module) (cd : Bool) :
    checkModule m.eraseMetadata cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.eraseMetadata.proposals) ∧
      checkTypes m.eraseMetadata.types = .ok () ∧
      checkDecls m.eraseMetadata (moduleCtx m.eraseMetadata cd) = .ok () ∧
      ∀ p ∈ m.eraseMetadata.code.zipIdx, CodeTypedB m.eraseMetadata cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_eraseMetadata_ok_iff m cd

/-- An output whose metadata is accepted has hint-free payload bodies. -/
theorem payload_noHint_of_checkMetadata {o : Output} (h : checkMetadata o = .ok ()) :
    ∀ c ∈ o.payload.code, ∀ j ∈ preorderList c.body, isHintedNode j = false :=
  Proofs.Wasm.Wax.Full.Compile.Validate.payload_noHint_of_checkMetadata h

/-- **The validity verdict of a metadata-checked output, characterized by `BodyB`.** -/
theorem checkModule_ok_iff_bodyB_of_checkMetadata {o : Output} {cd : Bool}
    (hm : checkMetadata o = .ok ()) :
    checkModule o.payload cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ o.payload.proposals) ∧
      checkTypes o.payload.types = .ok () ∧
      checkDecls o.payload (moduleCtx o.payload cd) = .ok () ∧
      ∀ p ∈ o.payload.code.zipIdx, CodeTypedB o.payload cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyB_of_checkMetadata hm

end Silmaril.Wasm.Wax.Full.Validate
