module

public import Silmaril.Formats.Parser.Defs
public import Silmaril.Semantics.WebTiles.Defs

/-!
# Web Tiles resources through the relational parser interface

This module connects the byte-to-AST parser category of `Silmaril.Formats.Parser` to the abstract
Web Tiles manifest `Silmaril.Semantics.WebTiles.TileManifest`. It adds no new manifest type: the
assembled tile is a `TileManifest` whose resource AST is a dependent sum over subresource kinds,
and every resource stays either `SubresourceAst.raw` bytes or a `SubresourceAst.typed` tree.

* `ParserObj.ofPartial` and `identityObj` are adapters as objects of the parser category. The
  identity-bytes adapter is the canonical total, functional parser whose AST is the input bytes.
* `Tile.Profile` is the abstract tile AST parameterised by its subresource AST types. Each kind
  `k` names a parser object `obj k`, and `classify` chooses a kind (or none) from the declared
  media type and path. `Tile.Typed P` is `Σ k, (P.obj k).AST` and `Tile.Manifest P` is
  `TileManifest (Typed P)`.
* `Tile.rawProfile` is the raw-bytes instantiation: it has no kinds, so every resource stays raw.
  `Tile.bytesProfile` is the typed instantiation by the identity-bytes adapter.
* `Tile.Declared`, `Tile.Resolver` and `Tile.TileInput` form the bytes-side seam. A declaration
  carries a path, an acquisition key `Ref` (a path, CID or blob reference supplied by a separate
  manifest reader), an optional media type and its remaining declared metadata (for example the
  effective MASL headers). The resolver is the caller's acquisition function; a `none` answer is
  missing data.
* `Tile.entryRel` and `Tile.Assembles` are the relational assembly specification, and
  `Tile.ExecProfile`, `Tile.assemble?` and `Tile.assembleWith?` the executable assembly for
  partial parsers. Errors distinguish missing data, a strict parse failure, and a missing `/` root.
* `Tile.annotate` pairs every assembled entry with its declaration, so metadata dropped by
  `TileManifest` stays available next to the assembled tile.

The resource contract is:

* an unclassified resource (`classify` answers `none`) stays raw, in every mode;
* in `Mode.strict`, the default used by `assemble?`, a classified resource whose parser rejects
  its bytes is an error;
* `Mode.rawFallback` is the explicit opt-in that keeps such a resource as raw bytes, through
  `Parser.fallback`, so a raw entry appears only where the typed parser rejects.

No manifest format (MASL, CAR, AT blob references), script, style, image or document semantics
is defined here. Those formats plug in as further kinds and parser objects.
-/

@[expose] public section

namespace Silmaril.Formats.Parser

open Silmaril.Formats.Tokenization (Bytes)

/-- A partial byte parser as an object of the parser category. -/
def ParserObj.ofPartial {A : Type} (parse : Bytes → Option A) : ParserObj :=
  ⟨A, _root_.Silmaril.Formats.Parser.ofPartial parse⟩

/-- The identity-bytes adapter: its AST is the complete input byte string. -/
def identityObj : ParserObj := ⟨Bytes, identity⟩

namespace Tile

open Silmaril.Semantics.WebTiles

/-! ## Subresource AST families -/

/-- A tile profile: subresource kinds, their parser objects, and the kind classifier. `classify`
    receives the declared media type and the resource path; `none` keeps the resource raw. -/
structure Profile where
  Kind : Type
  obj : Kind → ParserObj.{0}
  classify : Option String → String → Option Kind

/-- A typed subresource: a kind together with an AST of that kind's parser object. -/
abbrev Typed (P : Profile) : Type := Σ k : P.Kind, (P.obj k).AST

/-- The abstract tile AST of a profile, as the existing Web Tiles manifest. -/
abbrev Manifest (P : Profile) : Type := TileManifest (Typed P)

/-- The raw-bytes instantiation. No kind exists, so no resource is ever typed. -/
def rawProfile : Profile where
  Kind := Empty
  obj := Empty.elim
  classify _ _ := none

/-- The typed instantiation by the identity-bytes adapter, applied to every resource. -/
def bytesProfile : Profile where
  Kind := Unit
  obj _ := identityObj
  classify _ _ := some ()

/-! ## The bytes side: declarations and acquisition -/

/-- A declared resource before acquisition. `ref` is the key handed to the resolver. -/
structure Declared (Ref : Type) where
  path : String
  ref : Ref
  mediaType : Option String
  /-- Further declared name/value metadata, carried unchanged and not interpreted here. -/
  metadata : List (String × String) := []
  deriving DecidableEq, Repr

/-- The caller-supplied acquisition seam. `none` is missing data. Integrity of the returned bytes
    (CID or blob-size checks) is the caller's obligation and is not asserted here. -/
abbrev Resolver (Ref : Type) := Ref → Option Bytes

/-- An unassembled tile: a name and its declared resources. -/
structure TileInput (Ref : Type) where
  name : String
  declared : List (Declared Ref)
  deriving DecidableEq, Repr

/-- Whether a classified resource that fails to parse rejects the tile (`strict`, the default) or
    stays raw (`rawFallback`, explicit opt-in). Unclassified resources stay raw in both modes. -/
inductive Mode where
  | strict
  | rawFallback
  deriving DecidableEq, Repr

instance : Inhabited Mode := ⟨.strict⟩

/-! ## Relational assembly -/

/-- A resource kept as its bytes. -/
def rawRel {A : Type} : ParseRel (SubresourceAst A) := map SubresourceAst.raw identity

/-- A resource parsed by the parser object of kind `k`. -/
def typedRel (P : Profile) (k : P.Kind) : ParseRel (SubresourceAst (Typed P)) :=
  map (fun ast => SubresourceAst.typed ⟨k, ast⟩) (P.obj k).parse

/-- The resource relation chosen by the mode and the classification. -/
def entryRel (P : Profile) : Mode → Option P.Kind → ParseRel (SubresourceAst (Typed P))
  | _, none => rawRel
  | .strict, some k => typedRel P k
  | .rawFallback, some k => fallback (typedRel P k) rawRel

/-- One declaration is assembled to one manifest entry: same path, acquired bytes, and a parse
    of those bytes admitted by `entryRel`. -/
def EntryAssembles {Ref : Type} (P : Profile) (mode : Mode) (resolve : Resolver Ref)
    (d : Declared Ref) (entry : String × SubresourceAst (Typed P)) : Prop :=
  entry.1 = d.path ∧ ∃ bytes, resolve d.ref = some bytes ∧
    entryRel P mode (P.classify d.mediaType d.path) bytes entry.2

/-- A tile is an assembly of an input when the names agree and the declarations and entries
    correspond in order. -/
def Assembles {Ref : Type} (P : Profile) (mode : Mode) (resolve : Resolver Ref)
    (input : TileInput Ref) (tile : Manifest P) : Prop :=
  tile.name = input.name ∧ List.Forall₂ (EntryAssembles P mode resolve) input.declared tile.resources

/-! ## Executable assembly -/

/-- A profile whose kinds are given by executable partial parsers. -/
structure ExecProfile where
  Kind : Type
  Ast : Kind → Type
  parse : (k : Kind) → Bytes → Option (Ast k)
  classify : Option String → String → Option Kind

/-- The relational profile of an executable profile, through `ParserObj.ofPartial`. -/
def ExecProfile.toProfile (E : ExecProfile) : Profile where
  Kind := E.Kind
  obj k := ParserObj.ofPartial (E.parse k)
  classify := E.classify

/-- The executable raw-bytes instantiation. -/
def rawExec : ExecProfile where
  Kind := Empty
  Ast := Empty.elim
  parse k := k.elim
  classify _ _ := none

/-- The executable instantiation by the identity-bytes adapter. -/
def bytesExec : ExecProfile where
  Kind := Unit
  Ast _ := Bytes
  parse _ bytes := some bytes
  classify _ _ := some ()

inductive AssemblyError where
  /-- The resolver returned no bytes for the declaration at this path. -/
  | missingData (path : String)
  /-- In strict mode, the classified parser rejected the bytes at this path. -/
  | parseFailed (path : String)
  /-- No assembled entry has the path `/`. -/
  | missingRoot
  deriving DecidableEq, Repr

/-- Assemble one declaration. -/
def entry? {Ref : Type} (E : ExecProfile) (mode : Mode) (resolve : Resolver Ref)
    (d : Declared Ref) : Except AssemblyError (String × SubresourceAst (Typed E.toProfile)) :=
  match resolve d.ref with
  | none => .error (.missingData d.path)
  | some bytes =>
      match E.classify d.mediaType d.path with
      | none => .ok (d.path, .raw bytes)
      | some k =>
          match E.parse k bytes, mode with
          | some ast, _ => .ok (d.path, .typed ⟨k, ast⟩)
          | none, .strict => .error (.parseFailed d.path)
          | none, .rawFallback => .ok (d.path, .raw bytes)

/-- Assemble declarations in order, returning the first error. -/
def entries? {Ref : Type} (E : ExecProfile) (mode : Mode) (resolve : Resolver Ref) :
    List (Declared Ref) → Except AssemblyError (List (String × SubresourceAst (Typed E.toProfile)))
  | [] => .ok []
  | d :: ds =>
      match entry? E mode resolve d with
      | .error e => .error e
      | .ok entry =>
          match entries? E mode resolve ds with
          | .error e => .error e
          | .ok rest => .ok (entry :: rest)

theorem hasRoot_of_any {A : Type} {entries : List (String × A)}
    (h : entries.any (fun entry => entry.1 == "/") = true) : ∃ x, ("/", x) ∈ entries := by
  obtain ⟨⟨path, x⟩, hm, hp⟩ := List.any_eq_true.mp h
  obtain rfl := beq_iff_eq.mp hp
  exact ⟨x, hm⟩

/-- Acquire and parse every declared resource in the given mode, then check for the `/` root. -/
def assembleWith? {Ref : Type} (E : ExecProfile) (mode : Mode) (resolve : Resolver Ref)
    (input : TileInput Ref) : Except AssemblyError (Manifest E.toProfile) :=
  match entries? E mode resolve input.declared with
  | .error e => .error e
  | .ok entries =>
      if h : entries.any (fun entry => entry.1 == "/") = true then
        .ok { name := input.name, resources := entries, hasRoot := hasRoot_of_any h }
      else .error .missingRoot

/-- The default, strict assembly: a classified resource that fails to parse is an error. -/
def assemble? {Ref : Type} (E : ExecProfile) (resolve : Resolver Ref) (input : TileInput Ref) :
    Except AssemblyError (Manifest E.toProfile) :=
  assembleWith? E .strict resolve input

/-- Pair each declaration with the assembled resource at the same position. For an assembly
    (`Assembles`) the lists have equal length, so no declaration or metadata is dropped. -/
def annotate {Ref : Type} {P : Profile} (input : TileInput Ref) (tile : Manifest P) :
    List (Declared Ref × SubresourceAst (Typed P)) :=
  input.declared.zip (tile.resources.map Prod.snd)

end Tile

end Silmaril.Formats.Parser
