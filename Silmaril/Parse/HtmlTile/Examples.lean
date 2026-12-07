module

import Silmaril.Parse.HtmlTile.Defs
import Silmaril.Parse.Html.Thms
import Silmaril.Formats.Parser.Tile.Thms

/-! # Kernel-checked HTML tile assembly examples -/

namespace Silmaril.Parse.Html.TileExamples

open Silmaril.Formats.Parser Silmaril.Formats.Parser.Tile
open Silmaril.Semantics.WebTiles

def isTyped {A : Type} : SubresourceAst A → Bool
  | .raw _ => false
  | .typed _ => true

def outcome {P : Profile} : Except AssemblyError (Manifest P) → AssemblyError ⊕ List (String × Bool)
  | .error e => .inl e
  | .ok tile => .inr (tile.resources.map fun entry => (entry.1, isTyped entry.2))

def input : TileInput Nat :=
  { name := "hello"
    declared :=
      [ { path := "/", ref := 0, mediaType := some "text/html" }
      , { path := "/logo.png", ref := 1, mediaType := some "image/png" } ] }

def page : List UInt8 := "<main><img src=\"logo.png\"/></main>".toUTF8.data.toList
def broken : List UInt8 := "<div></span>".toUTF8.data.toList
def png : List UInt8 := [0x89, 0x50, 0x4E, 0x47]

def resolveGood : Resolver Nat
  | 0 => some page
  | 1 => some png
  | _ => none

def resolveBroken : Resolver Nat
  | 0 => some broken
  | 1 => some png
  | _ => none

def resolveMissing : Resolver Nat
  | 0 => some page
  | _ => none

/-! ## Typed path: the root is an HTML AST, the image stays raw -/

example : outcome (assemble? tileProfile .strict resolveGood input) =
    .inr [("/", true), ("/logo.png", false)] := by decide

example : (assemble? tileProfile .strict resolveGood input).toOption.map
    (fun tile => tile.resources.map fun entry => match entry.2 with
      | .typed ⟨.html, document⟩ => match document.children with
        | [.element "main" [] [.element "img" [("src", "logo.png")] []]] => true
        | _ => false
      | .raw bytes => bytes == png) = some [true, true] := by decide

/-! ## Parse failure and missing data -/

example : outcome (assemble? tileProfile .strict resolveBroken input) =
    .inl (.parseFailed "/") := by decide

example : outcome (assemble? tileProfile .lenient resolveBroken input) =
    .inr [("/", false), ("/logo.png", false)] := by decide

example : outcome (assemble? tileProfile .strict resolveMissing input) =
    .inl (.missingData "/logo.png") := by decide

/-! ## Raw path over the same input -/

example : outcome (assemble? rawExec .strict resolveBroken input) =
    .inr [("/", false), ("/logo.png", false)] := by decide

/-- The relational reading of the HTML adapter rejects the broken page. -/
example : ¬ accepts parserObj.parse broken := by
  rw [parserObj, ofPartial_accepts_iff]
  decide

end Silmaril.Parse.Html.TileExamples
