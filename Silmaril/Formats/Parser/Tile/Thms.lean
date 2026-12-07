module

public import Silmaril.Formats.Parser.Tile.Defs
import Silmaril.Proofs.Formats.Parser.Tile

/-!
# Web Tiles resource assembly: compatibility, fallback and missing data

The relational and executable assemblies agree exactly (`assembleWith?_eq_ok_iff`, and
`assemble?_eq_ok_iff` for the default strict mode). The resource contract is stated by
`entry?_unclassified` (unclassified stays raw), `entry?_strict_reject` and `assemble?_strict_reject`
(strict parse failure is an error) and `entry?_rawFallback_reject` (raw fallback only on opt-in).
`annotate_of_assembles` keeps every declaration and its metadata beside its entry.

A missing resource rejects the tile in every mode (`not_assembles_of_missing`,
`assembleWith?_missing`). Raw-fallback mode extends strict mode (`assembles_rawFallback_of_strict`,
`assembleWith?_rawFallback_of_strict`). It equals strict mode where the typed parser accepts and
keeps exactly the raw bytes where it rejects (`entryRel_rawFallback_of_accepts`,
`entryRel_rawFallback_of_reject`), so raw-fallback assembly succeeds whenever every resource is
resolved and a `/` entry is declared (`assembleWith?_rawFallback_ok`). The raw profile assembles
exactly the resolved bytes (`assembles_rawProfile_iff`), and the identity-bytes adapter types each
resource as its bytes (`entryRel_bytesProfile`).

These are properties of the assembly seam. They make no claim about a manifest format, about the
integrity of resolved bytes, or about the semantics of any resource.
-/

public section

namespace Silmaril.Formats.Parser.Tile

open Silmaril.Formats.Parser
open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Semantics.WebTiles

theorem identityObj_functional : Functional identityObj.parse :=
  Proofs.Formats.Parser.Tile.identityObj_functional

theorem identityObj_total : Total identityObj.parse :=
  Proofs.Formats.Parser.Tile.identityObj_total

theorem ofPartial_accepts_iff {A : Type} (parse : Bytes → Option A) (bytes : Bytes) :
    accepts (ParserObj.ofPartial parse).parse bytes ↔ (parse bytes).isSome :=
  Proofs.Formats.Parser.Tile.ofPartial_accepts_iff parse bytes

theorem rawRel_iff {A : Type} (bytes : Bytes) (r : SubresourceAst A) :
    rawRel bytes r ↔ r = .raw bytes :=
  Proofs.Formats.Parser.Tile.rawRel_iff bytes r

theorem entryRel_none (P : Profile) (mode : Mode) (bytes : Bytes) :
    parses (entryRel P mode none) bytes = {.raw bytes} :=
  Proofs.Formats.Parser.Tile.entryRel_none P mode bytes

theorem entryRel_rawFallback_of_accepts (P : Profile) (k : P.Kind) (bytes : Bytes)
    (h : accepts (P.obj k).parse bytes) :
    parses (entryRel P .rawFallback (some k)) bytes = parses (entryRel P .strict (some k)) bytes :=
  Proofs.Formats.Parser.Tile.entryRel_rawFallback_of_accepts P k bytes h

theorem entryRel_rawFallback_of_reject (P : Profile) (k : P.Kind) (bytes : Bytes)
    (h : ¬ accepts (P.obj k).parse bytes) :
    parses (entryRel P .rawFallback (some k)) bytes = {.raw bytes} :=
  Proofs.Formats.Parser.Tile.entryRel_rawFallback_of_reject P k bytes h

theorem entryRel_strict_le_rawFallback (P : Profile) (c : Option P.Kind) :
    entryRel P .strict c ≤ entryRel P .rawFallback c :=
  Proofs.Formats.Parser.Tile.entryRel_strict_le_rawFallback P c

theorem entryRel_rawFallback_accepts (P : Profile) (c : Option P.Kind) (bytes : Bytes) :
    accepts (entryRel P .rawFallback c) bytes :=
  Proofs.Formats.Parser.Tile.entryRel_rawFallback_accepts P c bytes

theorem entryRel_bytesProfile (mode : Mode) (bytes : Bytes)
    (r : SubresourceAst (Typed bytesProfile)) :
    entryRel bytesProfile mode (some ()) bytes r ↔ r = .typed ⟨(), bytes⟩ :=
  Proofs.Formats.Parser.Tile.entryRel_bytesProfile mode bytes r

theorem not_assembles_of_missing {Ref : Type} (P : Profile) (mode : Mode)
    (resolve : Resolver Ref) (input : TileInput Ref) (tile : Manifest P) {d : Declared Ref}
    (hd : d ∈ input.declared) (hmiss : resolve d.ref = none) :
    ¬ Assembles P mode resolve input tile :=
  Proofs.Formats.Parser.Tile.not_assembles_of_missing P mode resolve input tile hd hmiss

theorem assembles_rawFallback_of_strict {Ref : Type} (P : Profile) (resolve : Resolver Ref)
    (input : TileInput Ref) (tile : Manifest P) (h : Assembles P .strict resolve input tile) :
    Assembles P .rawFallback resolve input tile :=
  Proofs.Formats.Parser.Tile.assembles_rawFallback_of_strict P resolve input tile h

theorem assembles_rawProfile_iff {Ref : Type} (mode : Mode) (resolve : Resolver Ref)
    (input : TileInput Ref) (tile : Manifest rawProfile) :
    Assembles rawProfile mode resolve input tile ↔
      tile.name = input.name ∧
        List.Forall₂ (fun d entry => entry.1 = d.path ∧ ∃ bytes, resolve d.ref = some bytes ∧
          entry.2 = .raw bytes) input.declared tile.resources :=
  Proofs.Formats.Parser.Tile.assembles_rawProfile_iff mode resolve input tile

section Exec

variable {Ref : Type} (E : ExecProfile) (mode : Mode) (resolve : Resolver Ref)

theorem assembleWith?_eq_ok_iff {input : TileInput Ref} {tile : Manifest E.toProfile} :
    assembleWith? E mode resolve input = .ok tile ↔ Assembles E.toProfile mode resolve input tile :=
  Proofs.Formats.Parser.Tile.assembleWith?_eq_ok_iff E mode resolve

theorem assembleWith?_rawFallback_of_strict {input : TileInput Ref} {tile : Manifest E.toProfile}
    (h : assembleWith? E .strict resolve input = .ok tile) :
    assembleWith? E .rawFallback resolve input = .ok tile :=
  Proofs.Formats.Parser.Tile.assembleWith?_rawFallback_of_strict E resolve h

theorem assembleWith?_missing {input : TileInput Ref} {d : Declared Ref}
    (hd : d ∈ input.declared) (hmiss : resolve d.ref = none) :
    (assembleWith? E mode resolve input).toOption = none :=
  Proofs.Formats.Parser.Tile.assembleWith?_missing E mode resolve hd hmiss

theorem assembleWith?_rawFallback_ok {input : TileInput Ref}
    (hres : ∀ d ∈ input.declared, (resolve d.ref).isSome)
    (hroot : ∃ d ∈ input.declared, d.path = "/") :
    ∃ tile, assembleWith? E .rawFallback resolve input = .ok tile :=
  Proofs.Formats.Parser.Tile.assembleWith?_rawFallback_ok E resolve hres hroot

theorem assemble?_eq_ok_iff {input : TileInput Ref} {tile : Manifest E.toProfile} :
    assemble? E resolve input = .ok tile ↔ Assembles E.toProfile .strict resolve input tile :=
  Proofs.Formats.Parser.Tile.assembleWith?_eq_ok_iff E .strict resolve

/-! ### The resource contract -/

/-- An unclassified resource stays raw, in every mode. -/
theorem entry?_unclassified {d : Declared Ref} {bytes : Bytes} (hb : resolve d.ref = some bytes)
    (hc : E.classify d.mediaType d.path = none) :
    entry? E mode resolve d = .ok (d.path, .raw bytes) :=
  Proofs.Formats.Parser.Tile.entry?_unclassified E mode resolve hb hc

/-- In strict mode, a classified resource whose parser rejects its bytes is an error. -/
theorem entry?_strict_reject {d : Declared Ref} {bytes : Bytes} {k : E.Kind}
    (hb : resolve d.ref = some bytes) (hc : E.classify d.mediaType d.path = some k)
    (hp : E.parse k bytes = none) :
    entry? E .strict resolve d = .error (.parseFailed d.path) :=
  Proofs.Formats.Parser.Tile.entry?_strict_reject E resolve hb hc hp

/-- Raw fallback is the explicit opt-in that keeps a rejected classified resource raw. -/
theorem entry?_rawFallback_reject {d : Declared Ref} {bytes : Bytes} {k : E.Kind}
    (hb : resolve d.ref = some bytes) (hc : E.classify d.mediaType d.path = some k)
    (hp : E.parse k bytes = none) :
    entry? E .rawFallback resolve d = .ok (d.path, .raw bytes) :=
  Proofs.Formats.Parser.Tile.entry?_rawFallback_reject E resolve hb hc hp

/-- The default assembly rejects a tile with any rejected classified resource. -/
theorem assemble?_strict_reject {input : TileInput Ref} {d : Declared Ref} {bytes : Bytes}
    {k : E.Kind} (hd : d ∈ input.declared) (hb : resolve d.ref = some bytes)
    (hc : E.classify d.mediaType d.path = some k) (hp : E.parse k bytes = none) :
    (assemble? E resolve input).toOption = none :=
  Proofs.Formats.Parser.Tile.assemble?_strict_reject E resolve hd hb hc hp

end Exec

/-- Every declaration, with its metadata, is paired with the entry assembled from it. -/
theorem annotate_of_assembles {Ref : Type} {P : Profile} {mode : Mode} {resolve : Resolver Ref}
    {input : TileInput Ref} {tile : Manifest P} (h : Assembles P mode resolve input tile) :
    (annotate input tile).map Prod.fst = input.declared ∧
      ∀ x ∈ annotate input tile, EntryAssembles P mode resolve x.1 (x.1.path, x.2) :=
  Proofs.Formats.Parser.Tile.annotate_of_assembles h

end Silmaril.Formats.Parser.Tile
