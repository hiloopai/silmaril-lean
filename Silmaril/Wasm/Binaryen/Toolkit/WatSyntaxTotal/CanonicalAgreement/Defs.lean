module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

@[expose] public section

/-! # Canonical parsers in front of the unchanged fallback

`parseSupported?` tries the canonical parser and otherwise the certified `Source.module?`
fallback. `supportedWith P` is that same composition for an arbitrary candidate canonical parser
`P`; `parseSupported? = supportedWith (parseCanonical? · .extended)` holds by definition
(`parseSupported?_eq_supportedWith`).

Two properties of a candidate are what a canonical-parser change must establish:

* `CanonicalSound P`: every result of `P` re-renders to its input
  (`moduleSyntax? m = some x`). This holds for `parseCanonical?` under every
  `CanonicalPolicy` by `parseCanonical?_reifies`, which only uses the final re-render check.
* `CanonicalExtends P Q`: `Q` returns every result `P` returns. This is the Lean preservation
  obligation for replacing `P` by `Q`, and must be proved for the two concrete parsers.

From these, `supportedWith_preserves` gives preservation of **every** successful
`supportedWith P` result, on all inputs, using only the unchanged fallback and the determinism of
`ModuleT` (`Text.Core.watSyntax_functional`).
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit

/-- `parseSupported?`'s composition, for any candidate canonical parser `P`. -/
def supportedWith (P : Text.SExp → Option Wasm.Module) (x : Text.SExp) : Option Wasm.Module :=
  match P x with
  | some m => some m
  | none => (Wat.Source.module? x).map Subtype.val

/-- Every result of `P` re-renders to its input through the canonical builder. -/
def CanonicalSound (P : Text.SExp → Option Wasm.Module) : Prop :=
  ∀ ⦃x m⦄, P x = some m → Wat.moduleSyntax? m = some x

/-- `Q` returns every result that `P` returns. -/
def CanonicalExtends (P Q : Text.SExp → Option Wasm.Module) : Prop :=
  ∀ ⦃x m⦄, P x = some m → Q x = some m

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
