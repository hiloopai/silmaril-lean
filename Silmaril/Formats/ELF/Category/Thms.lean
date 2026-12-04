module

public import Silmaril.Formats.ELF.Category.Defs
public import Silmaril.Formats.Category.Parser.Thms
public import Silmaril.Formats.Category.Parser.Partition.Thms
import Silmaril.Proofs.Formats.ELF.Category.Readers

@[expose] public section

namespace Silmaril.Formats
open CategoryTheory

namespace ElfLike

theorem sliceAt_eq_some {X : ElfLike} {bytes : Bytes} {ast : X.parser.obj.ast}
    (parsed : X.parser.obj.rel bytes ast) {index : Nat} {region : Located Nat}
    (found : (X.regions ast)[index]? = some region) :
    ∃ part, X.sliceAt index bytes ast = some part := by
  have ⟨lo, hi⟩ := X.bounded parsed region (List.mem_of_getElem? found)
  exact ⟨_, by simpa [sliceAt, found, Span.bytes?] using
    Bytes.slice?_of_le (bytes := bytes) (stop := some region.span.stop) lo hi⟩

/-- The same indexed bytes are extracted before and after an `ElfLike` morphism. -/
theorem Hom.sliceAt_eq {X Y : ElfLike} (f : X ⟶ Y) (index : Nat) (bytes : Bytes)
    (ast : X.parser.obj.ast) :
    Y.sliceAt index bytes (f.parserHom.hom.fn ast) = X.sliceAt index bytes ast := by
  simp only [sliceAt, f.regions_preserved]

/-- On a known parse the partial transport extracts exactly the indexed slice. -/
theorem sliceDecoder_parse {X : ElfLike} {bytes : Bytes} {ast : X.parser.obj.ast} (index : Nat)
    (h : X.parser.obj.rel bytes ast) : (X.sliceDecoder index).parse bytes = X.sliceAt index bytes ast := by
  change (decoderOfFunctional X.parser.obj.rel bytes).bind _ = _
  rw [(decoderOfFunctional_graph _ X.parser.property _ _).mpr h]; rfl

end ElfLike

/-- A checked tree can supply the AST-only serializer of a lossless ELF-like view. -/
def LosslessElfLike.ofPartitionDecoder {Tag A H : Type}
    (decode : Bytes → Option (PartitionedParser.Packed Tag × A)) (fallback : Tag)
    (header : PartitionedParser.Packed Tag × A → H)
    (regions : PartitionedParser.Packed Tag × A → List (Located Nat))
    (bounded : ∀ {bytes ast}, (PartitionedParser.ofDecoder decode fallback).parser.obj.rel bytes ast →
      ∀ region ∈ regions ast, region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length) :
    LosslessElfLike :=
  ⟨ElfLike.ofPartition (PartitionedParser.ofDecoder decode fallback) header regions bounded,
    fun ast => Bytes.ofList ast.1.tree.bytes, PartitionedParser.ofDecoder_lossless decode fallback⟩

namespace ELF

theorem readObject_header {bytes : Bytes} {file : ObjectFile} (h : readObject bytes = some file) :
    readHeader bytes = some file.header := Proofs.Formats.ELF.Category.readObject_header h

def objectToHeader : objectParser ⟶ headerParser :=
  ⟨⟨ObjectFile.header, fun _ _ h => readObject_header h⟩⟩

theorem objectRegions_bounded {bytes : Formats.Bytes} {file : ObjectFile}
    (parsed : objectParser.obj.rel bytes file) : ∀ region ∈ objectRegions file,
      region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length :=
  Proofs.Formats.ELF.Category.objectRegions_bounded parsed

def objectElfLike : ElfLike := ⟨objectParser, Header, ObjectFile.header, objectRegions, objectRegions_bounded⟩

theorem checkedCst_spec {candidate : Formats.Bytes → Option Cst.File} {bytes : Formats.Bytes}
    {file : Cst.File} (h : checkedCst candidate bytes = some file) :
    file.Lossless (toReaderBytes bytes) ∧ objectParser.obj.rel bytes file.erase :=
  Proofs.Formats.ELF.Category.checkedCst_spec h

def cstToObject (candidate : Formats.Bytes → Option Cst.File) : cstParser candidate ⟶ objectParser :=
  ⟨⟨Cst.File.erase, fun _ _ h => (checkedCst_spec h).2⟩⟩

def cstToHeader (candidate : Formats.Bytes → Option Cst.File) : cstParser candidate ⟶ headerParser :=
  cstToObject candidate ≫ objectToHeader

namespace ParserCat

def objectToHeader : object ⟶ header := ⟨ELF.objectToHeader⟩

def cstToObject (candidate : Formats.Bytes → Option Cst.File) : cst candidate ⟶ object :=
  ⟨ELF.cstToObject candidate⟩

end ParserCat

def cstElfLike (candidate : Formats.Bytes → Option Cst.File) : ElfLike :=
  ⟨cstParser candidate, Header, Cst.File.header, objectRegions ∘ Cst.File.erase,
    fun h => objectRegions_bounded (checkedCst_spec h).2⟩

def cstToObjectElfLike (candidate : Formats.Bytes → Option Cst.File) :
    cstElfLike candidate ⟶ objectElfLike := ⟨cstToObject candidate, id, fun _ => rfl, fun _ => rfl⟩

theorem ofReaderBytes_toReaderBytes (bytes : Formats.Bytes) :
    ofReaderBytes (toReaderBytes bytes) = bytes := Proofs.Formats.ELF.Category.ofReaderBytes_toReaderBytes bytes

/-- A checked CST is lossless on its parse domain. For other values the total serializer
uses the empty byte string when layout resolution fails. -/
def cstLosslessElfLike (candidate : Formats.Bytes → Option Cst.File) : LosslessElfLike where
  base := cstElfLike candidate
  serialize file := ofReaderBytes (file.bytes.getD #[])
  lossless {bytes file} h := by
    have exactBytes : file.bytes = some (toReaderBytes bytes) := (checkedCst_spec h).1
    rw [exactBytes]; exact ofReaderBytes_toReaderBytes bytes

end ELF
end Silmaril.Formats
