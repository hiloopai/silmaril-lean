module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Context
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ParserDispatcher
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeParser
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalPolicy

@[expose] public section

/-! # Syntax-tree read-back of singleton numeric function type modules

The canonical syntax tree `moduleSyntax? (typeOnlyModule ps rs)` is read back by the production
parser `Wat.parseSupported?` to the same module. The proof composes three production facts and
never reduces a whole parser or builder call:

* `type_inverse`: the type production's syntax and its parser inverse;
* `parseType_head`: a successful type parse has the `type` head that `parseFields?` dispatches on;
* `typeOnlyModule_syntax_of`: the `moduleSyntax?` wrapper around that production, with the
  identifier context discharged by `anon_moduleContextAll`.

This is a statement about S-expression trees only. Rendering the tree to text and lexing it
back (`renderWatDocument?`, `sexpWatFullExec?`) are not part of this module.
-/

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

theorem parseModule_typeOnly_of {ps rs : List ValType} {x : Text.SExp}
    (hp : parseType? x = some (numericType ps rs)) :
    parseModule? (doc [L (K "module" :: [x])]) = some (typeOnlyModule ps rs) := by
  have hf : parseFields? [x] = some (typeOnlyModule ps rs) :=
    parseFields?_single_type (parseType_head hp) hp
  unfold parseModule?
  rw [toList?_listOf]
  change (toList? (listOf (K "module" :: [x]))) >>= (fun z =>
      match z with
      | .atom (.sym "module") :: fields => parseFields? fields
      | _ => none) = _
  rw [toList?_listOf]
  exact hf

theorem parseSupported_typeOnly_of {ps rs : List ValType} {x : Text.SExp}
    (hp : parseType? x = some (numericType ps rs))
    (hs : moduleSyntax? (typeOnlyModule ps rs) =
      some (doc [L (K "module" :: [x])])) :
    parseSupported? (doc [L (K "module" :: [x])]) =
      some (typeOnlyModule ps rs) := by
  have hc : parseCanonical? (doc [L (K "module" :: [x])]) =
      some (typeOnlyModule ps rs) := by
    unfold parseCanonical? parseCanonicalWith?
    rw [parseModule_typeOnly_of hp]
    simp [hs]
  unfold parseSupported?
  rw [parseCanonicalWith?_mono _ hc]

/-- **Syntax-tree read-back.** The canonical tree of a singleton numeric function type module
exists and the production parser returns exactly that module from it. -/
theorem typeOnly_syntax_readback {ps rs : List ValType}
    (hp : ∀ t ∈ ps, NumVal t) (hr : ∀ t ∈ rs, NumVal t)
    (hpl : ps.length < 2 ^ 32) (hrl : rs.length < 2 ^ 32) :
    ∃ x, moduleSyntax? (typeOnlyModule ps rs) = some x ∧
      parseSupported? x = some (typeOnlyModule ps rs) := by
  obtain ⟨x, hs, hpx⟩ := type_inverse hp hr hpl hrl
  have hm := typeOnlyModule_syntax_of (typeOnlyModule_context_ok ps rs) hs
  exact ⟨_, hm, parseSupported_typeOnly_of hpx hm⟩

theorem numericTypeOnly_parserComplete : CanonicalTreeParserComplete NumericTypeOnly := by
  rintro m x ⟨ps, rs, hp, hr, hpl, hrl, rfl⟩ hx
  obtain ⟨y, hy, hpy⟩ := typeOnly_syntax_readback hp hr hpl hrl
  rw [hx] at hy
  cases hy
  exact ⟨_, hpy⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
