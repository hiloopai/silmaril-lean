module

public import Silmaril.Wasm.Wax.Full.Correspondence.Front.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Front.Tests

public section

namespace Silmaril.Wasm.Wax.Full.Correspondence

/-- Production accepts the empty block comment. The partial lexical
relation lacks a block-comment rule, regardless of the choice of specializer. -/
theorem partialFieldGrammar.blockCommentGap (selection : Options → Source → Source → Prop) :
    parseString "/**/" = .ok [] ∧ ¬ Front (partialFieldGrammar selection) :=
  Proofs.Wasm.Wax.Full.Correspondence.Front.partialFieldGap selection

end Silmaril.Wasm.Wax.Full.Correspondence
