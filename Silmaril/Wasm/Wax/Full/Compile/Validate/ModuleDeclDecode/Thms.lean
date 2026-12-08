module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.ModuleDecl.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DecodedDetached.Thms

public section

/-! # The declarative module verdict for binary-decoder outputs

The decoder counterpart of `ModuleDecl.checkModule_ok_iff_decl_of_resolve`: for any output
of the binary decoder (`Binary.Decode.decodeModule`), the production module verdict over
`TypeSectionOkD` and `DeclsOk`. It takes `DecodedDetached.decodeModule_payload_detached` (the
decoder's payload bodies are detached) as given, and applies
`checkModule_ok_iff_decl_detached`. It claims nothing about metadata acceptance or decoding
completeness.

A separate header from `ModuleDecl.Thms`: importing the decoder brings `Silmaril.Wasm`'s
`Module` into scope, which would shadow `Target.Module` for every importer of
`ModuleDecl.Thms` working in the `Silmaril.Wasm.Wax.Full.Validate` namespace.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

/-- **The module verdict, declaratively**, for the payload of any binary-decoder output. -/
theorem checkModule_ok_iff_decl_of_decode {bytes : ByteArray} {d : Binary.Decode.Decoded}
    {cd : Bool} (h : Binary.Decode.decodeModule bytes = .ok d) :
    checkModule d.output.payload cd = .ok ↔
      (cd = true ∨ Target.Proposal.customDescriptors ∉ d.output.payload.proposals) ∧
      TypeSectionOkD d.output.payload.types ∧
      DeclsOk d.output.payload (moduleCtx d.output.payload cd) ∧
      ∀ p ∈ d.output.payload.code.zipIdx, CodeTypedB d.output.payload cd p :=
  checkModule_ok_iff_decl_detached (decodeModule_payload_detached h)

end Silmaril.Wasm.Wax.Full.Validate
