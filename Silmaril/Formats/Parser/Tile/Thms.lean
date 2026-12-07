module

public import Silmaril.Formats.Parser.Tile.Defs
import Silmaril.Proofs.Formats.Parser.Tile

/-!
# Web Tiles resource assembly: compatibility, fallback and missing data

The relational and executable assemblies agree exactly (`assemble?_eq_ok_iff`). A missing
resource rejects the tile in both (`not_assembles_of_missing`, `assemble?_missing`). Lenient mode
extends strict mode (`assembles_lenient_of_strict`, `assemble?_lenient_of_strict`). It equals
strict mode where the typed parser accepts and keeps exactly the raw bytes where it rejects
(`entryRel_lenient_of_accepts`, `entryRel_lenient_of_reject`), so lenient assembly succeeds
whenever every resource is resolved and a `/` entry is declared (`assemble?_lenient_ok`). The raw
profile assembles exactly the resolved bytes (`assembles_rawProfile_iff`), and the identity-bytes
adapter types each resource as its bytes (`entryRel_bytesProfile`).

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

theorem entryRel_lenient_of_accepts (P : Profile) (k : P.Kind) (bytes : Bytes)
    (h : accepts (P.obj k).parse bytes) :
    parses (entryRel P .lenient (some k)) bytes = parses (entryRel P .strict (some k)) bytes :=
  Proofs.Formats.Parser.Tile.entryRel_lenient_of_accepts P k bytes h

theorem entryRel_lenient_of_reject (P : Profile) (k : P.Kind) (bytes : Bytes)
    (h : ¬ accepts (P.obj k).parse bytes) :
    parses (entryRel P .lenient (some k)) bytes = {.raw bytes} :=
  Proofs.Formats.Parser.Tile.entryRel_lenient_of_reject P k bytes h

theorem entryRel_strict_le_lenient (P : Profile) (c : Option P.Kind) :
    entryRel P .strict c ≤ entryRel P .lenient c :=
  Proofs.Formats.Parser.Tile.entryRel_strict_le_lenient P c

theorem entryRel_lenient_accepts (P : Profile) (c : Option P.Kind) (bytes : Bytes) :
    accepts (entryRel P .lenient c) bytes :=
  Proofs.Formats.Parser.Tile.entryRel_lenient_accepts P c bytes

theorem entryRel_bytesProfile (mode : Mode) (bytes : Bytes)
    (r : SubresourceAst (Typed bytesProfile)) :
    entryRel bytesProfile mode (some ()) bytes r ↔ r = .typed ⟨(), bytes⟩ :=
  Proofs.Formats.Parser.Tile.entryRel_bytesProfile mode bytes r

theorem not_assembles_of_missing {Ref : Type} (P : Profile) (mode : Mode)
    (resolve : Resolver Ref) (input : TileInput Ref) (tile : Manifest P) {d : Declared Ref}
    (hd : d ∈ input.declared) (hmiss : resolve d.ref = none) :
    ¬ Assembles P mode resolve input tile :=
  Proofs.Formats.Parser.Tile.not_assembles_of_missing P mode resolve input tile hd hmiss

theorem assembles_lenient_of_strict {Ref : Type} (P : Profile) (resolve : Resolver Ref)
    (input : TileInput Ref) (tile : Manifest P) (h : Assembles P .strict resolve input tile) :
    Assembles P .lenient resolve input tile :=
  Proofs.Formats.Parser.Tile.assembles_lenient_of_strict P resolve input tile h

theorem assembles_rawProfile_iff {Ref : Type} (mode : Mode) (resolve : Resolver Ref)
    (input : TileInput Ref) (tile : Manifest rawProfile) :
    Assembles rawProfile mode resolve input tile ↔
      tile.name = input.name ∧
        List.Forall₂ (fun d entry => entry.1 = d.path ∧ ∃ bytes, resolve d.ref = some bytes ∧
          entry.2 = .raw bytes) input.declared tile.resources :=
  Proofs.Formats.Parser.Tile.assembles_rawProfile_iff mode resolve input tile

section Exec

variable {Ref : Type} (E : ExecProfile) (mode : Mode) (resolve : Resolver Ref)

theorem assemble?_eq_ok_iff {input : TileInput Ref} {tile : Manifest E.toProfile} :
    assemble? E mode resolve input = .ok tile ↔ Assembles E.toProfile mode resolve input tile :=
  Proofs.Formats.Parser.Tile.assemble?_eq_ok_iff E mode resolve

theorem assemble?_lenient_of_strict {input : TileInput Ref} {tile : Manifest E.toProfile}
    (h : assemble? E .strict resolve input = .ok tile) :
    assemble? E .lenient resolve input = .ok tile :=
  Proofs.Formats.Parser.Tile.assemble?_lenient_of_strict E resolve h

theorem assemble?_missing {input : TileInput Ref} {d : Declared Ref}
    (hd : d ∈ input.declared) (hmiss : resolve d.ref = none) :
    (assemble? E mode resolve input).toOption = none :=
  Proofs.Formats.Parser.Tile.assemble?_missing E mode resolve hd hmiss

theorem assemble?_lenient_ok {input : TileInput Ref}
    (hres : ∀ d ∈ input.declared, (resolve d.ref).isSome)
    (hroot : ∃ d ∈ input.declared, d.path = "/") :
    ∃ tile, assemble? E .lenient resolve input = .ok tile :=
  Proofs.Formats.Parser.Tile.assemble?_lenient_ok E resolve hres hroot

end Exec

end Silmaril.Formats.Parser.Tile
