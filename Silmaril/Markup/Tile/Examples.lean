module

public import Silmaril.Markup.Tile.Defs
import Silmaril.Markup.Tile.Thms
meta import Silmaril.Markup.Tile.Defs

/-! # End-to-end HTML tile examples

A canonical MASL manifest is rendered to bytes, parsed by the MASL producer `parseRawTile`, its
resources acquired through a caller lookup, and assembled by the HTML tile profile. The `#guard`
checks run the whole byte pipeline. The resource-level contract is also checked in the kernel.

The CIDs are syntactic fixtures; no CID is checked against its bytes. -/

@[expose] public section

namespace Silmaril.Markup.Tile.Examples

open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.WebTiles
open Silmaril.Formats.Dasl.Masl (Value Model render?)
open Silmaril.Markup.Tile

def cidRoot : Cid := ⟨[1, 0x55, 0, 1, 1], by decide⟩
def cidApp : Cid := ⟨[1, 0x55, 0, 1, 2], by decide⟩
def cidLogo : Cid := ⟨[1, 0x55, 0, 1, 3], by decide⟩

def entry (cid : Cid) (mediaType : String) : Value :=
  .map (.objCons "src" (.scalar (.link cid))
    (.objCons "content-type" (.scalar (.data (.string mediaType))) .objNil))

def manifestValue : Value :=
  .map (.objCons "name" (.scalar (.data (.string "html tile")))
    (.objCons "resources"
      (.map (.objCons "/" (entry cidRoot "text/html")
        (.objCons "/app.html" (entry cidApp "text/html")
          (.objCons "/logo.png" (entry cidLogo "image/png") .objNil)))) .objNil))

def model : Model :=
  { value := manifestValue
    mode := .bundle
    rawSrc := none
    src := none
    resources :=
      [ { path := "/", src := cidRoot, metadata := entry cidRoot "text/html" }
      , { path := "/app.html", src := cidApp, metadata := entry cidApp "text/html" }
      , { path := "/logo.png", src := cidLogo, metadata := entry cidLogo "image/png" } ] }

def manifestBytes : Bytes := (render? model).getD []

def rootPage : Bytes := "<main><a href='app.html'>App</a></main>".toUTF8.data.toList
def appPage : Bytes := "<div><p>ok</p></div>".toUTF8.data.toList
def brokenPage : Bytes := "<div></span>".toUTF8.data.toList
def png : Bytes := [0x89, 0x50, 0x4E, 0x47]

def lookupWith (app : Bytes) (logo : Option Bytes) : ResourceLookup := fun cid =>
  if cid == cidRoot then some rootPage
  else if cid == cidApp then some app
  else if cid == cidLogo then logo
  else none

def lookupGood : ResourceLookup := lookupWith appPage (some png)
def lookupBroken : ResourceLookup := lookupWith brokenPage (some png)
def lookupMissing : ResourceLookup := lookupWith appPage none

def isTyped {A : Type} : Silmaril.Semantics.WebTiles.SubresourceAst A → Bool
  | .raw _ => false
  | .typed _ => true

/-- The error, or each path with whether it is typed. -/
def outcome : Except LoadError Loaded → LoadError ⊕ List (String × Bool)
  | .error e => .inl e
  | .ok loaded => .inr (loaded.tile.resources.map fun entry => (entry.1, isTyped entry.2))

/-! ## The byte pipeline -/

#guard (parseRawTile lookupGood manifestBytes).isOk

-- Typed HTML for both `text/html` resources; the PNG is unclassified and stays raw.
#guard outcome (load? .strict lookupGood manifestBytes) ==
  .inr [("/", true), ("/app.html", true), ("/logo.png", false)]

-- The parsed root document.
#guard match load? .strict lookupGood manifestBytes with
  | .ok loaded => match loaded.tile.resources with
    | ("/", .typed ⟨.html, document⟩) :: _ => match document.children with
      | [.element "main" [] [.element "a" [("href", "app.html")] [.text "App"]]] => true
      | _ => false
    | _ => false
  | .error _ => false

-- Strict mode: a rejected `text/html` resource fails the load.
#guard outcome (load? .strict lookupBroken manifestBytes) ==
  .inl (.assembly (.parseFailed "/app.html"))

-- Explicit raw fallback keeps the rejected resource as raw bytes.
#guard outcome (load? .rawFallback lookupBroken manifestBytes) ==
  .inr [("/", true), ("/app.html", false), ("/logo.png", false)]

#guard match load? .rawFallback lookupBroken manifestBytes with
  | .ok loaded => match loaded.tile.resources with
    | [_, ("/app.html", .raw bytes), ("/logo.png", .raw logo)] => bytes == brokenPage && logo == png
    | _ => false
  | .error _ => false

-- Missing data is reported by the producer, before assembly.
#guard outcome (load? .strict lookupMissing manifestBytes) ==
  .inl (.producer (.missingResource "/logo.png"))

-- Metadata: each assembled entry keeps its declared path, CID and media type.
#guard match load? .strict lookupGood manifestBytes with
  | .ok loaded => loaded.annotated.map (fun x =>
      (x.1.path, x.1.ref.declaration.src == cidLogo, x.1.ref.mediaType)) ==
      [("/", false, some "text/html"), ("/app.html", false, some "text/html"),
        ("/logo.png", true, some "image/png")]
  | .error _ => false

/-! ## The resource contract, kernel-checked -/

def resourceOf (path : String) (cid : Cid) (mediaType : String) (bytes : Bytes) : RawResource :=
  { declaration := { path := path, src := cid, metadata := entry cid mediaType }
    bytes := bytes
    mediaType := some mediaType }

example : entry? htmlExec .strict resolveRaw (declare (resourceOf "/app.html" cidApp
    "text/html" brokenPage)) = .error (.parseFailed "/app.html") :=
  entry_strict_reject _ rfl (by decide)

example : entry? htmlExec .rawFallback resolveRaw (declare (resourceOf "/app.html" cidApp
    "text/html" brokenPage)) = .ok ("/app.html", .raw brokenPage) :=
  entry_rawFallback_reject _ rfl (by decide)

example : entry? htmlExec .strict resolveRaw (declare (resourceOf "/logo.png" cidLogo
    "image/png" png)) = .ok ("/logo.png", .raw png) :=
  entry_unclassified .strict _ (by decide)

example : (entry? htmlExec .strict resolveRaw
    (declare (resourceOf "/app.html" cidApp "text/html" appPage))).toOption.map
      (fun e => isTyped e.2) = some true := by decide

end Silmaril.Markup.Tile.Examples
