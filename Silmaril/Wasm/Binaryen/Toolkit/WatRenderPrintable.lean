module

public import Silmaril.Wasm.Binaryen.Toolkit.WatRender

@[expose] public section

/-! # Documents the canonical WAT renderer prints without a failing check

`renderWatDocumentWith? watAtomText` re-lexes its own output and fails if the lexer disagrees
(`WatRender.lean`). `WatPrintable` describes trees on which that check provably passes
(`WatRenderComplete.lean`):

* `.sym t`: `t` is a non-empty run of `Tidchar`s, and not `$` followed by more characters,
  which would read back as an identifier;
* `.id n`: `n` is a non-empty run of `Tidchar`s;
* `.str bs`: every byte is printed literally (`Wat.Print.literalByte`: printable ASCII other
  than `"` and `\`), and there are fewer than `2 ^ 32` of them;
* lists are proper, and no list starts with a `.sym` beginning with `@`, which would open an
  annotation.

Excluded, and why:
* Strings with other bytes. `watAtomText` writes them as `\hh` escapes, which the executable
  lexer of this check does not read. `renderWatDocument?` covers them through its byte-lexer
  fallback, which is not covered here.
* Quoted identifiers `$"…"`: `watAtomText` writes `$` followed by the name, so a name with
  non-`Tidchar` characters is not a token.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit

open Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- Atoms that `watAtomText` writes as a single token. -/
def WatAtomOK : Atom → Prop
  | .sym t => t.toList ≠ [] ∧ (∀ c ∈ t.toList, IsIdChar c) ∧
      ¬ (t.toList.head? = some '$' ∧ 2 ≤ t.toList.length)
  | .id n => n.toList ≠ [] ∧ ∀ c ∈ n.toList, IsIdChar c
  | .str bs => (∀ b ∈ bs, Wasm.Wat.Print.literalByte b = true) ∧ bs.length < 2 ^ 32

/-- Trees that the canonical renderer prints and reads back. -/
inductive WatPrintable : SExp → Prop where
  | atom {a : Atom} : WatAtomOK a → WatPrintable (.atom a)
  | list {xs : List SExp} : (∀ x ∈ xs, WatPrintable x) →
      (∀ t, xs.head? = some (.atom (.sym t)) → t.toList.head? ≠ some '@') →
      WatPrintable (listOf xs)

/-- Documents whose top-level trees are all `WatPrintable`. -/
def WatDocument (tree : SExp) : Prop := ∃ trees, tree = doc trees ∧ ∀ x ∈ trees, WatPrintable x

end Silmaril.Wasm.Binaryen.Toolkit
