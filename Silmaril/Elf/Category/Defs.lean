module

public import Silmaril.Elf.Facts.Thms
public import Silmaril.Formats.ELF.Category.Defs

@[expose] public section

namespace Silmaril.Elf
open CategoryTheory
open Silmaril.Formats
open Silmaril.X86.Link (Blob)

/-- The verification API's ELF64 metadata parse, at its native blob carrier. -/
def parseRelation : FunEncCat Blob := ⟨⟨File, Parses⟩, fun _ _ _ => parses_unique⟩

def blobParser : FunRelParser := (FunRelParser.ofFunEncCat Blob).obj parseRelation

def byteParser : ByteUnambiguousRelationCat := (FunEncCat.pullFunctor blobOf).obj parseRelation

def bytesToBlob : FunRelParser.ofByteUnambiguous.obj byteParser ⟶ blobParser :=
  ⟨⟨some ∘ blobOf, id, fun h => ⟨_, rfl, h⟩⟩⟩

def headerView := parseRelation.view File.header

def sectionsView := parseRelation.view File.sections

def symbolsView (table : Table) := parseRelation.view (fun a => a.symbols table)

def neededView := parseRelation.view File.needed

def relocsView (sel : File.RelocSel) := parseRelation.view (fun a => a.relocs sel)

def toHeader : parseRelation ⟶ headerView := parseRelation.toView File.header

def toSections : parseRelation ⟶ sectionsView := parseRelation.toView File.sections

def toSymbols (table : Table) : parseRelation ⟶ symbolsView table := parseRelation.toView (·.symbols table)

def toNeeded : parseRelation ⟶ neededView := parseRelation.toView File.needed

def toRelocs (sel : File.RelocSel) : parseRelation ⟶ relocsView sel := parseRelation.toView (·.relocs sel)

def blobPER : PER Blob := PER.ofRelation parseRelation.obj.rel

def bytePER : PER Bytes := PER.ofRelation byteParser.obj.rel

/-- The metadata parser can expose section descriptors without reading their payloads.
Restrict the byte view to files whose advertised file-backed spans all fit. -/
def boundedByteParser : ByteUnambiguousRelationCat :=
  ⟨⟨File, fun bytes file => byteParser.obj.rel bytes file ∧
    ∀ region ∈ ELF.sectionRegions Section.header file.sections,
      region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length⟩,
    fun _ _ _ h k => byteParser.property h.1 k.1⟩

def byteElfLike : ElfLike :=
  ⟨boundedByteParser, ELF.Header, File.header, ELF.sectionRegions Section.header ∘ File.sections,
    fun h => h.2⟩

def boundedToByte : boundedByteParser ⟶ byteParser := ⟨⟨id, fun _ _ h => h.1⟩⟩

end Silmaril.Elf
