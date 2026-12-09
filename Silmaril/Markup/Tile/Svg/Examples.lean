module

public import Silmaril.Markup.Tile.Svg.Defs
import Silmaril.Markup.Tile.Svg.Thms
public import Silmaril.Markup.Tile.Examples
meta import Silmaril.Markup.Tile.Svg.Defs
meta import Silmaril.Markup.Tile.Examples

/-! # End-to-end HTML and SVG tile examples

A canonical MASL manifest declares a `text/html` page, an `image/svg+xml` icon, an
`application/xml` document and a PNG. It is rendered to bytes, read by the MASL producer and
assembled by `markupExec`. The fixture CIDs are syntactic only; no CID is checked against bytes.
The fixtures of `Markup.Tile.Examples` (`entry`, `rootPage`, `png`, `isTyped`, `resourceOf`) are
reused unchanged. -/

@[expose] public section

namespace Silmaril.Markup.Tile.Svg.Examples

open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.WebTiles
open Silmaril.Formats.Dasl.Masl (Value Model render?)
open Silmaril.Markup.Tile
open Silmaril.Markup.Tile.Svg
open Silmaril.Markup.Tile.Examples (entry rootPage png isTyped resourceOf cidRoot)

def cidData : Cid := ⟨[1, 0x55, 0, 1, 4], by decide⟩
def cidIcon : Cid := ⟨[1, 0x55, 0, 1, 5], by decide⟩
def cidPng : Cid := ⟨[1, 0x55, 0, 1, 6], by decide⟩

def manifestValue : Value :=
  .map (.objCons "name" (.scalar (.data (.string "html and svg tile")))
    (.objCons "resources"
      (.map (.objCons "/" (entry cidRoot "text/html")
        (.objCons "/data.xml" (entry cidData "application/xml")
          (.objCons "/icon.svg" (entry cidIcon "image/svg+xml")
            (.objCons "/logo.png" (entry cidPng "image/png") .objNil))))) .objNil))

def model : Model :=
  { value := manifestValue
    mode := .bundle
    rawSrc := none
    src := none
    resources :=
      [ { path := "/", src := cidRoot, metadata := entry cidRoot "text/html" }
      , { path := "/data.xml", src := cidData, metadata := entry cidData "application/xml" }
      , { path := "/icon.svg", src := cidIcon, metadata := entry cidIcon "image/svg+xml" }
      , { path := "/logo.png", src := cidPng, metadata := entry cidPng "image/png" } ] }

def manifestBytes : Bytes := (render? model).getD []

def icon : Bytes :=
  "<svg xmlns='http://www.w3.org/2000/svg'><circle r='4'/></svg>".toUTF8.toList
/-- Well-formed XML whose root is not in the SVG namespace: the SVG parser rejects it. -/
def plainSvg : Bytes := "<svg><circle r='4'/></svg>".toUTF8.toList
/-- Well-formed XML that is deliberately left untyped. -/
def data : Bytes := "<data><item/></data>".toUTF8.toList

def lookupWith (iconBytes : Bytes) (pngBytes : Option Bytes) : ResourceLookup := fun cid =>
  if cid == cidRoot then some rootPage
  else if cid == cidData then some data
  else if cid == cidIcon then some iconBytes
  else if cid == cidPng then pngBytes
  else none

def lookupGood : ResourceLookup := lookupWith icon (some png)
def lookupBadSvg : ResourceLookup := lookupWith plainSvg (some png)
def lookupMissing : ResourceLookup := lookupWith icon none

def outcome {E : ExecProfile} : Except LoadError (LoadedWith E) → LoadError ⊕ List (String × Bool)
  | .error e => .inl e
  | .ok loaded => .inr (loaded.tile.resources.map fun entry => (entry.1, isTyped entry.2))

/-! ## The byte pipeline -/

#guard (parseRawTile lookupGood manifestBytes).isOk

-- HTML and SVG are typed; `application/xml` and the PNG are unclassified and stay raw.
#guard outcome (loadWith? markupExec .strict lookupGood manifestBytes) ==
  .inr [("/", true), ("/data.xml", false), ("/icon.svg", true), ("/logo.png", false)]

-- The parsed SVG root.
#guard match loadWith? markupExec .strict lookupGood manifestBytes with
  | .ok loaded => match loaded.tile.resources with
    | [_, _, ("/icon.svg", .typed ⟨.svg, document⟩), _] => match document.root with
      | .mk "svg" [] [.element (.mk "circle" [_] [])] => true
      | _ => false
    | _ => false
  | .error _ => false

-- The existing HTML-only profile on the same bytes: SVG stays raw, HTML is still typed.
#guard (match load? .strict lookupGood manifestBytes with
  | .ok loaded => .inr (loaded.tile.resources.map fun entry => (entry.1, isTyped entry.2))
  | .error e => .inl e) ==
    (.inr [("/", true), ("/data.xml", false), ("/icon.svg", false), ("/logo.png", false)] :
      LoadError ⊕ List (String × Bool))

-- Strict mode: an `image/svg+xml` resource the SVG parser rejects fails the load.
#guard outcome (loadWith? markupExec .strict lookupBadSvg manifestBytes) ==
  .inl (.assembly (.parseFailed "/icon.svg"))

-- Explicit raw fallback keeps it as raw bytes.
#guard match loadWith? markupExec .rawFallback lookupBadSvg manifestBytes with
  | .ok loaded => match loaded.tile.resources with
    | [("/", .typed _), ("/data.xml", .raw d), ("/icon.svg", .raw s), ("/logo.png", .raw p)] =>
        d == data && s == plainSvg && p == png
    | _ => false
  | .error _ => false

-- Missing data is reported by the producer.
#guard outcome (loadWith? markupExec .strict lookupMissing manifestBytes) ==
  .inl (.producer (.missingResource "/logo.png"))

-- Metadata: each entry keeps its declared path, media type and CID.
#guard match loadWith? markupExec .strict lookupGood manifestBytes with
  | .ok loaded => loaded.annotated.map (fun x =>
      (x.1.path, x.1.ref.mediaType, x.1.ref.declaration.src == cidIcon)) ==
      [("/", some "text/html", false), ("/data.xml", some "application/xml", false),
        ("/icon.svg", some "image/svg+xml", true), ("/logo.png", some "image/png", false)]
  | .error _ => false

/-! ## The SVG contract, kernel-checked -/

example : entry? markupExec .strict resolveRaw
    (declare (resourceOf "/icon.svg" cidIcon "image/svg+xml" plainSvg)) =
      .error (.parseFailed "/icon.svg") :=
  entry_svg_strict_reject _ rfl (by decide +kernel)

example : entry? markupExec .rawFallback resolveRaw
    (declare (resourceOf "/icon.svg" cidIcon "image/svg+xml" plainSvg)) =
      .ok ("/icon.svg", .raw plainSvg) :=
  entry_svg_rawFallback_reject _ rfl (by decide +kernel)

example : entry? markupExec .strict resolveRaw
    (declare (resourceOf "/data.xml" cidData "application/xml" data)) =
      .ok ("/data.xml", .raw data) :=
  entry_unclassified .strict _ (by decide) (by decide)

example : (entry? markupExec .strict resolveRaw
    (declare (resourceOf "/icon.svg" cidIcon "image/svg+xml" icon))).toOption.map
      (fun e => isTyped e.2) = some true := by decide +kernel

end Silmaril.Markup.Tile.Svg.Examples
