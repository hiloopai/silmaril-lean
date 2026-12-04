module

public import Silmaril.Formats.Category.Parser.Partition.Defs
public import Silmaril.Formats.Category.Thms
public import Silmaril.Formats.ELF.Cst

@[expose] public section

namespace Silmaril.Formats
open CategoryTheory

/-- A deterministic binary object parser with a header and an ordered table of tagged,
file-backed regions. The tags are format-specific. -/
structure ElfLike where
  parser : ByteUnambiguousRelationCat
  Header : Type
  header : parser.obj.ast → Header
  regions : parser.obj.ast → List (Located Nat)
  bounded : ∀ {bytes ast}, parser.obj.rel bytes ast → ∀ region ∈ regions ast,
    region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length

namespace ElfLike

/-- Over the fixed byte carrier, preserving the table also preserves each slice's bytes. -/
@[ext] structure Hom (X Y : ElfLike) where
  parserHom : X.parser ⟶ Y.parser
  onHeader : X.Header → Y.Header
  header_commutes : ∀ ast, Y.header (parserHom.hom.fn ast) = onHeader (X.header ast)
  regions_preserved : ∀ ast, Y.regions (parserHom.hom.fn ast) = X.regions ast

instance : Category ElfLike where
  Hom := Hom
  id X := ⟨𝟙 X.parser, id, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨f.parserHom ≫ g.parserHom, g.onHeader ∘ f.onHeader,
    fun a => (g.header_commutes _).trans (congrArg g.onHeader (f.header_commutes a)),
    fun a => (g.regions_preserved _).trans (f.regions_preserved a)⟩
  id_comp _ := Hom.ext rfl rfl
  comp_id _ := Hom.ext rfl rfl
  assoc _ _ _ := Hom.ext rfl rfl

def forget : ElfLike ⥤ ByteUnambiguousRelationCat where
  obj X := X.parser
  map f := f.parserHom
  map_id _ := rfl
  map_comp _ _ := rfl

def toFunRel : ElfLike ⥤ FunRelParser := forget ⋙ FunRelParser.ofByteUnambiguous

/-- Attach named, possibly overlapping regions to the same parser that carries the
disjoint byte tree. The tree and the overlay share their AST and success relation. -/
def ofPartition {Tag : Type} (p : PartitionedParser Tag) {H : Type} (header : p.parser.obj.ast → H)
    (regions : p.parser.obj.ast → List (Located Nat))
    (bounded : ∀ {bytes ast}, p.parser.obj.rel bytes ast → ∀ region ∈ regions ast,
      region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length) : ElfLike :=
  ⟨p.parser, H, header, regions, bounded⟩

def headerView (X : ElfLike) : ByteUnambiguousRelationCat := FunEncCat.view X.parser X.header

def toHeader (X : ElfLike) : X.parser ⟶ X.headerView := FunEncCat.toView X.parser X.header

def sliceAt (X : ElfLike) (index : Nat) (bytes : Bytes) (ast : X.parser.obj.ast) : Option Bytes :=
  (X.regions ast)[index]?.bind fun region => region.span.bytes? bytes

/-- A relational parser may require classical choice to recover the unique parse. -/
noncomputable def sliceDecoder (X : ElfLike) (index : Nat) : DecoderParser :=
  ⟨Bytes, Bytes, fun bytes => (decoderOfFunctional X.parser.obj.rel bytes).bind (X.sliceAt index bytes)⟩

def bytesDecoder : DecoderParser := ⟨Bytes, Bytes, some⟩

/-- Transport a successful indexed region read to the extracted bytes. -/
noncomputable def toSlice (X : ElfLike) (index : Nat) : X.sliceDecoder index ⟶ bytesDecoder :=
  ⟨(X.sliceDecoder index).parse, id, fun {x _} h => (Option.bind_fun_some ((X.sliceDecoder index).parse x)).trans h⟩

end ElfLike

/-- A serializer recovers the exact source of every successful parse. -/
structure LosslessElfLike where
  base : ElfLike
  serialize : base.parser.obj.ast → Bytes
  lossless : ∀ {bytes ast}, base.parser.obj.rel bytes ast → serialize ast = bytes

namespace LosslessElfLike

/-- The full category over `ElfLike` on objects equipped with a serializer. -/
instance : Category LosslessElfLike := inferInstanceAs (Category (InducedCategory ElfLike base))

def forget : LosslessElfLike ⥤ ElfLike := inducedFunctor base

end LosslessElfLike

namespace ELF

/-- Adapt the shared octet carrier to the existing ELF bit-vector reader. -/
def toReaderBytes (bytes : Formats.Bytes) : Bytes := bytes.data.data.map UInt8.toBitVec

def ofReaderBytes (bytes : Bytes) : Formats.Bytes := ⟨⟨bytes.map UInt8.ofBitVec⟩⟩

def headerParser : ByteUnambiguousRelationCat := parserRelation (readHeader ∘ toReaderBytes)

def objectParser : ByteUnambiguousRelationCat := parserRelation (readObject ∘ toReaderBytes)

/-- The section kind tags each file-backed region. Null and NOBITS entries have no payload. -/
def sectionRegions {A : Type} (header : A → SectionHeader) (sections : List A) : List (Located Nat) :=
  sections.filterMap fun entry =>
    let h := header entry
    if h.kind = 0 ∨ h.kind = 8 then none else some ⟨h.kind, ⟨h.offset, h.offset + h.size⟩⟩

def objectRegions (file : ObjectFile) : List (Located Nat) :=
  sectionRegions ObjectSection.header file.sections

/-- Validate a proposed CST against the exact source and the existing object reader. -/
def checkedCst (candidate : Formats.Bytes → Option Cst.File) (bytes : Formats.Bytes) :
    Option Cst.File := do
  let file ← candidate bytes
  guard (file.bytes = some (toReaderBytes bytes) ∧ readObject (toReaderBytes bytes) = some file.erase)
  pure file

def cstParser (candidate : Formats.Bytes → Option Cst.File) : ByteUnambiguousRelationCat :=
  parserRelation (checkedCst candidate)

/-- The concrete parser objects generated by the ELF readers and checked CSTs. -/
inductive IsElfParser : ObjectProperty ByteUnambiguousRelationCat
  | header : IsElfParser headerParser
  | object : IsElfParser objectParser
  | cst (candidate : Formats.Bytes → Option Cst.File) : IsElfParser (cstParser candidate)

abbrev ParserCat := IsElfParser.FullSubcategory

namespace ParserCat

def header : ParserCat := ⟨headerParser, .header⟩
def object : ParserCat := ⟨objectParser, .object⟩
def cst (candidate : Formats.Bytes → Option Cst.File) : ParserCat := ⟨cstParser candidate, .cst candidate⟩

def toFunRel : ParserCat ⥤ FunRelParser := IsElfParser.ι ⋙ FunRelParser.ofByteUnambiguous

end ParserCat
end ELF
end Silmaril.Formats
