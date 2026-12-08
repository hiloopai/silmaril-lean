module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.HintFree.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.ProducerDetached

public section

/-! # The text resolver's payload bodies are detached

`HintFree`'s `checkModule_ok_iff_bodyB_detached` assumes that every payload body is a
detached body `(detachHints b).1`. Here that hypothesis is discharged for the production
text resolver `Resolve.module_`, for every options value and every input module it
accepts:

* `resolve_payload_detached`: every body of a resolved payload is `(detachHints b).1`.
* `checkModule_ok_iff_bodyB_of_resolve`: the module equivalence for a resolved payload,
  with no hypothesis beyond the resolver's success.

The proof follows the resolver's code loop (`forIn` invariant) and needs no fuel or size
bound; the resolver's definition is unchanged. `checkTypes` and `checkDecls` stay
executable conditions on the right, as in `HintFree` (`TypeSection` and `DeclSection`
characterize them separately). The binary decoder (`Binary.Decode.Module`) is not
covered here. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Every body of a resolved payload is a detached body.** -/
theorem resolve_payload_detached {opts : Resolve.Options} {m0 : Target.Text.Module}
    {o : Output} (h : Resolve.module_ opts m0 = .ok o) :
    ∀ c ∈ o.payload.code, ∃ b, c.body = (detachHints b).1 :=
  Proofs.Wasm.Wax.Full.Compile.Validate.resolve_payload_detached h

/-- **The verdict of a resolved payload, characterized by `BodyB`.** -/
theorem checkModule_ok_iff_bodyB_of_resolve {opts : Resolve.Options}
    {m0 : Target.Text.Module} {o : Output} {cd : Bool}
    (h : Resolve.module_ opts m0 = .ok o) :
    checkModule o.payload cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ o.payload.proposals) ∧
      checkTypes o.payload.types = .ok () ∧
      checkDecls o.payload (moduleCtx o.payload cd) = .ok () ∧
      ∀ p ∈ o.payload.code.zipIdx, CodeTypedB o.payload cd p :=
  checkModule_ok_iff_bodyB_detached (resolve_payload_detached h)

end Silmaril.Wasm.Wax.Full.Validate
