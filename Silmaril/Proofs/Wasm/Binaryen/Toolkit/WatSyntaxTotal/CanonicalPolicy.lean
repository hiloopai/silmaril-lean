module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse

@[expose] public section

/-! # Canonical-parser rejection of indirect-call heads (pre-change evidence)

Stated against the canonical parser **as it is before any canonical-policy change**: a token
list headed by `call_indirect` or `return_call_indirect` is rejected for every fuel and **every**
tail, including no operands. With three or more following tokens the head reaches `parseMemoryOp?`
(no memory operator has this name) and then `parseNullary?`; with fewer it reaches
`parseNullary?` directly; both are `none`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text

theorem callIndirect_head_none (fuel : Nat) (xs : List Text.SExp) :
    parseInstructionsFuel? fuel (K "call_indirect" :: xs) = none := by
  have hd : (parseNullary? "call_indirect").isNone = true := by decide +kernel
  cases fuel with
  | zero => rfl
  | succ f =>
    rcases xs with _ | ⟨t, _ | ⟨tu, _ | ⟨r, rest⟩⟩⟩ <;>
      simp_all [parseInstructionsFuel?, parseMemoryOp?, Text.Core.memOps]

theorem returnCallIndirect_head_none (fuel : Nat) (xs : List Text.SExp) :
    parseInstructionsFuel? fuel (K "return_call_indirect" :: xs) = none := by
  have hd : (parseNullary? "return_call_indirect").isNone = true := by decide +kernel
  cases fuel with
  | zero => rfl
  | succ f =>
    rcases xs with _ | ⟨t, _ | ⟨tu, _ | ⟨r, rest⟩⟩⟩ <;>
      simp_all [parseInstructionsFuel?, parseMemoryOp?, Text.Core.memOps]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
