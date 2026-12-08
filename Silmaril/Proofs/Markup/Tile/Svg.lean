module

public import Silmaril.Markup.Tile.Svg.Defs
import Silmaril.Formats.Parser.Tile.Thms
import Silmaril.Formats.Xml.Adapter.Thms
import Silmaril.Proofs.Markup.Tile

public section

namespace Silmaril.Proofs.Markup.Tile.Svg

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.WebTiles
open Silmaril.Markup.Tile
open Silmaril.Markup.Tile.Svg

/-! ## Generic loader -/

theorem load?_eq_loadWith? (mode : Mode) (lookup : ResourceLookup) (bytes : Bytes) :
    load? mode lookup bytes =
      (loadWith? htmlExec mode lookup bytes).map (fun l => ⟨l.raw, l.tile⟩) := by
  unfold load? loadWith?
  cases parseRawTile lookup bytes with
  | error e => rfl
  | ok raw =>
      dsimp only
      cases assembleWith? htmlExec mode resolveRaw (inputOf raw) <;> rfl

theorem loadWith?_sound {E : ExecProfile} {mode : Mode} {lookup : ResourceLookup} {bytes : Bytes}
    {loaded : LoadedWith E} (h : loadWith? E mode lookup bytes = .ok loaded) :
    parseRawTile lookup bytes = .ok loaded.raw ∧
      Assembles E.toProfile mode resolveRaw (inputOf loaded.raw) loaded.tile := by
  unfold loadWith? at h
  split at h
  · cases h
  · rename_i raw hraw
    split at h
    · cases h
    · rename_i tile htile
      cases h
      exact ⟨hraw, (assembleWith?_eq_ok_iff E mode resolveRaw).mp htile⟩

theorem loadWith?_annotated {E : ExecProfile} {mode : Mode} {lookup : ResourceLookup}
    {bytes : Bytes} {loaded : LoadedWith E} (h : loadWith? E mode lookup bytes = .ok loaded) :
    loaded.annotated.map (fun x => x.1.ref) = loaded.raw.resources := by
  have hann := (annotate_of_assembles (loadWith?_sound h).2).1
  have : loaded.annotated.map (fun x => x.1.ref) =
      (loaded.annotated.map Prod.fst).map Declared.ref := by simp [List.map_map, Function.comp_def]
  rw [this, LoadedWith.annotated, hann, Proofs.Markup.Tile.inputOf_refs]

theorem loadWith?_producer_error {E : ExecProfile} {mode : Mode} {lookup : ResourceLookup}
    {bytes : Bytes} {e : TileParseError} (h : parseRawTile lookup bytes = .error e) :
    loadWith? E mode lookup bytes = .error (.producer e) := by
  simp [loadWith?, h]

/-! ## One classified entry -/

theorem entry?_classified {Ref : Type} {E : ExecProfile} {mode : Mode} {resolve : Resolver Ref}
    {d : Declared Ref} {bytes : Bytes} {k : E.Kind} (hb : resolve d.ref = some bytes)
    (hc : E.classify d.mediaType d.path = some k) :
    entry? E mode resolve d =
      match E.parse k bytes, mode with
      | some ast, _ => .ok (d.path, .typed ⟨k, ast⟩)
      | none, .strict => .error (.parseFailed d.path)
      | none, .rawFallback => .ok (d.path, .raw bytes) := by
  unfold entry?
  rw [hb]
  dsimp only
  split
  · rename_i heq; simp [hc] at heq
  · rename_i k' heq
    rw [hc] at heq
    cases heq
    rfl

/-! ## Classification -/

theorem classify_html {resource : RawResource} (h : resource.mediaType = some "text/html") :
    markupExec.classify (declare resource).mediaType (declare resource).path = some .html := by
  simp [markupExec, Svg.classify, declare, h, Silmaril.Markup.WebTiles.htmlResourceParser]

theorem classify_svg {resource : RawResource} (h : resource.mediaType = some "image/svg+xml") :
    markupExec.classify (declare resource).mediaType (declare resource).path = some .svg := by
  simp [markupExec, Svg.classify, declare, h, Silmaril.Markup.WebTiles.htmlResourceParser,
    svgMediaType]

theorem classify_other {resource : RawResource} (hh : resource.mediaType ≠ some "text/html")
    (hs : resource.mediaType ≠ some "image/svg+xml") :
    markupExec.classify (declare resource).mediaType (declare resource).path = none := by
  simp [markupExec, Svg.classify, declare, Silmaril.Markup.WebTiles.htmlResourceParser,
    svgMediaType, hh, hs]

/-! ## The SVG contract -/

theorem entry_unclassified (mode : Mode) (resource : RawResource)
    (hh : resource.mediaType ≠ some "text/html") (hs : resource.mediaType ≠ some "image/svg+xml") :
    entry? markupExec mode resolveRaw (declare resource) =
      .ok (resource.declaration.path, .raw resource.bytes) :=
  entry?_unclassified markupExec mode resolveRaw rfl (classify_other hh hs)

theorem entry_svg_typed (mode : Mode) (resource : RawResource)
    (h : resource.mediaType = some "image/svg+xml") {doc : Silmaril.Formats.Svg.Document}
    (hp : Silmaril.Formats.Svg.parse? resource.bytes = some doc) :
    entry? markupExec mode resolveRaw (declare resource) =
      .ok (resource.declaration.path, .typed ⟨.svg, doc⟩) := by
  rw [entry?_classified (E := markupExec) (bytes := resource.bytes) rfl (classify_svg h)]
  have hp' : markupExec.parse .svg resource.bytes = some doc := hp
  rw [hp']
  rfl

theorem entry_svg_strict_reject (resource : RawResource)
    (h : resource.mediaType = some "image/svg+xml")
    (hp : Silmaril.Formats.Svg.parse? resource.bytes = none) :
    entry? markupExec .strict resolveRaw (declare resource) =
      .error (.parseFailed resource.declaration.path) :=
  entry?_strict_reject markupExec resolveRaw (k := .svg) rfl (classify_svg h) hp

theorem entry_svg_rawFallback_reject (resource : RawResource)
    (h : resource.mediaType = some "image/svg+xml")
    (hp : Silmaril.Formats.Svg.parse? resource.bytes = none) :
    entry? markupExec .rawFallback resolveRaw (declare resource) =
      .ok (resource.declaration.path, .raw resource.bytes) :=
  entry?_rawFallback_reject markupExec resolveRaw (k := .svg) rfl (classify_svg h) hp

theorem svg_typed_wellFormed {bytes : Bytes} {doc : Silmaril.Formats.Svg.Document}
    (hp : Silmaril.Formats.Svg.parse? bytes = some doc) :
    accepts Silmaril.Formats.Xml.Adapter.xmlRel bytes :=
  Silmaril.Formats.Xml.Adapter.accepts_xmlRel_of_svgRel ⟨doc, hp⟩

/-! ## Compatibility with `htmlExec` -/

theorem entry_eq_html (mode : Mode) (resource : RawResource)
    (hs : resource.mediaType ≠ some "image/svg+xml") :
    entry? markupExec mode resolveRaw (declare resource) =
      (entry? htmlExec mode resolveRaw (declare resource)).map
        (fun e => (e.1, liftHtml e.2)) := by
  by_cases hh : resource.mediaType = some "text/html"
  · rw [entry?_classified (E := markupExec) (bytes := resource.bytes) rfl (classify_html hh),
      entry?_classified (E := htmlExec) (bytes := resource.bytes) rfl
        (Proofs.Markup.Tile.classify_html hh)]
    have h1 : markupExec.parse .html resource.bytes = Silmaril.Parse.Html.parse? resource.bytes :=
      rfl
    have h2 : htmlExec.parse .html resource.bytes = Silmaril.Parse.Html.parse? resource.bytes :=
      rfl
    rw [h1, h2]
    cases Silmaril.Parse.Html.parse? resource.bytes <;> cases mode <;> rfl
  · rw [entry_unclassified mode resource hh hs,
      Proofs.Markup.Tile.entry_unclassified mode resource hh]
    rfl

end Silmaril.Proofs.Markup.Tile.Svg
