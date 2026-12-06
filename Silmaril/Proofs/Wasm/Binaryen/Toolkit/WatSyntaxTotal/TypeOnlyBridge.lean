module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeOnly
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Module
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeParser

@[expose] public section

/-! # Compositional type-only read-back boundary -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem typeOnlyModule_context_ok (ps rs : List ValType) :
    (moduleContextAll (typeOnlyModule ps rs)).Ok :=
  (anon_moduleContextAll (typeOnlyModule ps rs)).ok

theorem typeOnlyModule_syntax_of {ps rs : List ValType} {x : Text.SExp}
    (hc : (moduleContextAll (typeOnlyModule ps rs)).Ok)
    (hs : typeSyntax? (numericType ps rs) = some x) :
    moduleSyntax? (typeOnlyModule ps rs) =
      some (doc [L (K "module" :: [x])]) := by
  have hc2 : (moduleContextAll { types := [numericType ps rs] }).Ok := by
    simpa only [typeOnlyModule] using hc
  simp [moduleSyntax?, typeOnlyModule, hs, hc2]

theorem parseSupported_typeOnly_of {ps rs : List ValType} {x : Text.SExp}
    (hp : parseType? x = some (numericType ps rs))
    (hx : ∃ xs, toList? x = some (.atom (.sym "type") :: xs))
    (hs : moduleSyntax? (typeOnlyModule ps rs) =
      some (doc [L (K "module" :: [x])])) :
    parseSupported? (doc [L (K "module" :: [x])]) =
      some (typeOnlyModule ps rs) := by
  have hf := parseFields_single_type hx hp
  have hm : Wat.parseModule? (doc [L (K "module" :: [x])]) =
      some (typeOnlyModule ps rs) := by
    change Wat.parseFields? [x] = some (typeOnlyModule ps rs)
    exact hf
  have hc : Wat.parseCanonical? (doc [L (K "module" :: [x])]) =
      some (typeOnlyModule ps rs) := by
    unfold Wat.parseCanonical?
    rw [hm]
    simp [hs]
  unfold Wat.parseSupported?
  rw [hc]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
