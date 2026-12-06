module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeOnly
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeOnlyBridge
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeParser

@[expose] public section

/-! # Syntax-tree round-trip for the singleton numeric type-only profile

This theorem targets the canonical S-expression tree and `parseSupported?`. It does not claim
text rendering, executable lexing, or WAT acceptance through an external implementation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem typeOnlyModule_syntax_roundtrip {ps rs : List ValType}
    (hp : ∀ t ∈ ps, NumVal t) (hr : ∀ t ∈ rs, NumVal t)
    (hpl : ps.length < 2 ^ 32) (hrl : rs.length < 2 ^ 32) :
    ∃ x, moduleSyntax? (typeOnlyModule ps rs) = some x ∧
      parseSupported? x = some (typeOnlyModule ps rs) := by
  obtain ⟨tx, htx, hptx⟩ :=
    Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.type_inverse hp hr hpl hrl
  have hc := Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeOnlyModule_context_ok ps rs
  have hs := Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeOnlyModule_syntax_of hc htx
  obtain ⟨xs, hxeq⟩ := Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseType_head hptx
  have hp' := Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseSupported_typeOnly_of
    hptx ⟨xs, hxeq⟩ hs
  exact ⟨_, hs, hp'⟩

theorem typeOnlyModule_empty_syntax_roundtrip :
    ∃ x, moduleSyntax? (typeOnlyModule [] []) = some x ∧
      parseSupported? x = some (typeOnlyModule [] []) :=
  typeOnlyModule_syntax_roundtrip (by simp) (by simp)
    (by decide) (by decide)

theorem typeOnlyModule_nonempty_syntax_roundtrip :
    ∃ x, moduleSyntax? (typeOnlyModule [.num (.int .i32)] [.num (.int .i64)]) = some x ∧
      parseSupported? x = some (typeOnlyModule [.num (.int .i32)] [.num (.int .i64)]) :=
  typeOnlyModule_syntax_roundtrip (by intro t ht; simp at ht; subst t; exact .i32)
    (by intro t ht; simp at ht; subst t; exact .i64)
    (by decide) (by decide)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
