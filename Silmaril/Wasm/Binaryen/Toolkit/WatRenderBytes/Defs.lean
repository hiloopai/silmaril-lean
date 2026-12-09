module

public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderPrintable

@[expose] public section

/-! # Documents the canonical WAT renderer prints with byte escapes

`WatPrintable` (`WatRenderPrintable.lean`) asks every string byte to be printed literally,
because the original executable lexer reads no escapes. `renderWatDocument?` (`WatRender.lean`)
has a third, byte-capable route: when its two original routes fail, it prints with the same
`watAtomText` (non-literal bytes as `\hh`) and checks the text with the byte-escape lexer
`sexpWatByteExec?`. `WatBytePrintable` describes the trees covered by that route:

* `.sym t` and `.id n`: exactly as in `WatAtomOK`;
* `.str bs`: **any** bytes, fewer than `2 ^ 32` of them. The bytes need not be printable or
  valid UTF-8: the payload is a raw byte string, and each non-literal byte is written as one
  `\hh` escape;
* lists are proper, and no list starts with a `.sym` beginning with `@`.

These are trees of atoms. Wasm names, which must be valid UTF-8, are a separate matter for the
module profile, not this lexical layer.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit

open Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- Atoms that `watAtomText` writes as a single token of the byte-escape lexer. -/
def WatByteAtomOK : Atom → Prop
  | .sym t => t.toList ≠ [] ∧ (∀ c ∈ t.toList, IsIdChar c) ∧
      ¬ (t.toList.head? = some '$' ∧ 2 ≤ t.toList.length)
  | .id n => n.toList ≠ [] ∧ ∀ c ∈ n.toList, IsIdChar c
  | .str bs => bs.length < 2 ^ 32

/-- Trees that the canonical renderer's byte route prints and reads back. -/
inductive WatBytePrintable : SExp → Prop where
  | atom {a : Atom} : WatByteAtomOK a → WatBytePrintable (.atom a)
  | list {xs : List SExp} : (∀ x ∈ xs, WatBytePrintable x) →
      (∀ t, xs.head? = some (.atom (.sym t)) → t.toList.head? ≠ some '@') →
      WatBytePrintable (listOf xs)

/-- Documents whose top-level trees are all `WatBytePrintable`. -/
def WatByteDocument (tree : SExp) : Prop :=
  ∃ trees, tree = doc trees ∧ ∀ x ∈ trees, WatBytePrintable x

end Silmaril.Wasm.Binaryen.Toolkit
