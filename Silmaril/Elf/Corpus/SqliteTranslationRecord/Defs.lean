module

public import Silmaril.Elf.TranslationRecord.Defs
public import Silmaril.Elf.Corpus.SqliteBufferLeaves.Defs
public import Silmaril.Elf.Corpus.SqliteLeaves.Defs
public import Silmaril.Formats.Dasl.CallGraph.Refinement.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteTranslationRecord

open Silmaril.Formats.Dasl.TranslationRecord
open Silmaril.Formats.Dasl.CallGraph (Provenance artifactDigest)
open Silmaril.X86
open Silmaril.Elf.TranslationRecord (pureProfile bufferProfile modelId Invocation)
open Silmaril.Elf.Corpus.SqliteBufferLeaves

def provenance : Provenance :=
  ⟨"2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6",
    modelId, "sqlite-3541-og-threadsafe-get4/v1"⟩

def threadsafeDecl : Decl :=
  ⟨SqliteLeaves.Entry.threadsafe.name, .pure, ⟨26, 2854, 0x1cb2e, 0x1cb2e, 6⟩, pureProfile false,
    SqliteLeaves.Entry.threadsafe.code.map (fun b => b.toNat.toUInt8), "sqlite/threadsafe-return-one/v1"⟩

def getDecl : Decl :=
  ⟨"sqlite3Get4byte", .buffer, ⟨26, 1294, 0x29c41, 0x29c41, 5⟩, bufferProfile .get4,
    Og.get4.code.map (fun b => b.toNat.toUInt8), "be-get4/v1"⟩

def manifest : Manifest := ⟨provenance, [threadsafeDecl, getDecl]⟩

def threadsafeRow : Row := ⟨threadsafeDecl, ["pure-accumulator"], ["return-slot"], .candidate⟩
def getRow : Row := ⟨getDecl, ["buffer-get4"], ["return-slot", "readable-buffer"], .candidate⟩

def record : Record := ⟨provenance, [threadsafeRow, getRow]⟩

def programs : String → Option PureLeaf.Program
  | "sqlite/threadsafe-return-one/v1" => some ⟨.constant 1, []⟩
  | _ => none

abbrev checker := Silmaril.Elf.TranslationRecord.checker programs

/-- Host replay verifies this whole-file digest identity. The executable and
file spans below can be checked on the kernel byte oracle independently. -/
def DigestMatches : Prop := artifactDigest Og.raw = provenance.artifactSha256

def Bound (p : Provenance) (d : Decl) : Prop :=
  artifactDigest Og.raw = p.artifactSha256 ∧
  Link.ElfBind.CodeAt Og.file d.extent.va.toNat (Elf.TranslationRecord.code d) ∧
  (Link.DynElf.Rd.le d.extent.fileOffset.toNat d.extent.size.toNat).run (Link.DynElf.blobRead Og.file) =
    some (Silmaril.X86.Link.Blob.valueLE (Elf.TranslationRecord.code d))

def machine (invoke : Decl → Invocation) : Semantics checker :=
  Elf.TranslationRecord.semantics programs invoke (record.provenance.modelId = modelId) Bound
    (· ∈ manifest.required)

end Silmaril.Elf.Corpus.SqliteTranslationRecord
