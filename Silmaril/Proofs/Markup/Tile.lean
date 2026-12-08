module

public import Silmaril.Markup.Tile.Defs
import Silmaril.Formats.Parser.Tile.Thms

public section

namespace Silmaril.Proofs.Markup.Tile

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.WebTiles
open Silmaril.Markup.Tile

theorem classify_html {resource : RawResource} (h : resource.mediaType = some "text/html") :
    htmlExec.classify (declare resource).mediaType (declare resource).path = some .html := by
  simp [htmlExec, classify, declare, h, Silmaril.Markup.WebTiles.htmlResourceParser]

theorem classify_other {resource : RawResource} (h : resource.mediaType ≠ some "text/html") :
    htmlExec.classify (declare resource).mediaType (declare resource).path = none := by
  simp [htmlExec, classify, declare, Silmaril.Markup.WebTiles.htmlResourceParser]
  exact h

theorem entry_unclassified (mode : Mode) (resource : RawResource)
    (h : resource.mediaType ≠ some "text/html") :
    entry? htmlExec mode resolveRaw (declare resource) =
      .ok (resource.declaration.path, .raw resource.bytes) :=
  entry?_unclassified htmlExec mode resolveRaw rfl (classify_other h)

theorem entry_strict_reject (resource : RawResource) (h : resource.mediaType = some "text/html")
    (hparse : Silmaril.Parse.Html.parse? resource.bytes = none) :
    entry? htmlExec .strict resolveRaw (declare resource) =
      .error (.parseFailed resource.declaration.path) :=
  entry?_strict_reject htmlExec resolveRaw (k := .html) rfl (classify_html h) hparse

theorem entry_rawFallback_reject (resource : RawResource)
    (h : resource.mediaType = some "text/html")
    (hparse : Silmaril.Parse.Html.parse? resource.bytes = none) :
    entry? htmlExec .rawFallback resolveRaw (declare resource) =
      .ok (resource.declaration.path, .raw resource.bytes) :=
  entry?_rawFallback_reject htmlExec resolveRaw (k := .html) rfl (classify_html h) hparse

theorem entry_of_adaptResource (mode : Mode) (resource : RawResource)
    (doc : Silmaril.Parse.Html.Document)
    (h : adaptResource (.parseTyped Silmaril.Markup.WebTiles.htmlResourceParser) resource =
      .ok (.typed doc)) :
    entry? htmlExec mode resolveRaw (declare resource) =
      .ok (resource.declaration.path, .typed ⟨.html, doc⟩) := by
  by_cases hm : resource.mediaType = some "text/html"
  · cases hp : Silmaril.Parse.Html.parse? resource.bytes with
    | none => simp [adaptResource, Silmaril.Markup.WebTiles.htmlResourceParser, hm, hp] at h
    | some d =>
        have hd : d = doc := by
          simp [adaptResource, Silmaril.Markup.WebTiles.htmlResourceParser, hm, hp] at h
          exact h
        subst hd
        unfold entry?
        dsimp only [resolveRaw]
        split
        · rename_i heq; rw [classify_html hm] at heq; cases heq
        · rename_i k heq
          rw [classify_html hm] at heq
          cases heq
          cases k
          split
          · rename_i ast hast
            have hast' : Silmaril.Parse.Html.parse? resource.bytes = some ast := hast
            rw [hp] at hast'
            cases hast'
            rfl
          all_goals simp_all [htmlExec, declare]
  · simp [adaptResource, Silmaril.Markup.WebTiles.htmlResourceParser, hm] at h

theorem inputOf_refs (raw : RawTile) : (inputOf raw).declared.map Declared.ref = raw.resources := by
  simp [inputOf, declare, List.map_map, Function.comp_def]

theorem load?_producer_error {mode : Mode} {lookup : ResourceLookup} {bytes : Bytes}
    {e : TileParseError} (h : parseRawTile lookup bytes = .error e) :
    load? mode lookup bytes = .error (.producer e) := by
  simp [load?, h]

theorem load?_sound {mode : Mode} {lookup : ResourceLookup} {bytes : Bytes} {loaded : Loaded}
    (h : load? mode lookup bytes = .ok loaded) :
    parseRawTile lookup bytes = .ok loaded.raw ∧
      Assembles htmlExec.toProfile mode resolveRaw (inputOf loaded.raw) loaded.tile := by
  unfold load? at h
  split at h
  · cases h
  · rename_i raw hraw
    split at h
    · cases h
    · rename_i tile htile
      cases h
      exact ⟨hraw, (assembleWith?_eq_ok_iff htmlExec mode resolveRaw).mp htile⟩

theorem load?_annotated {mode : Mode} {lookup : ResourceLookup} {bytes : Bytes} {loaded : Loaded}
    (h : load? mode lookup bytes = .ok loaded) :
    loaded.annotated.map (fun x => x.1.ref) = loaded.raw.resources := by
  have hann := (annotate_of_assembles (load?_sound h).2).1
  have : loaded.annotated.map (fun x => x.1.ref) =
      (loaded.annotated.map Prod.fst).map Declared.ref := by simp [List.map_map, Function.comp_def]
  rw [this, Loaded.annotated, hann, inputOf_refs]

end Silmaril.Proofs.Markup.Tile
