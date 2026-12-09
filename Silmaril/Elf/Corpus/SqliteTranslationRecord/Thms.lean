module

public import Silmaril.Elf.Corpus.SqliteTranslationRecord.Defs
public import Silmaril.Elf.Corpus.SqliteTranslationRecord.WireFixture
public import Silmaril.Formats.Dasl.TranslationRecord.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord.Replay

public section

namespace Silmaril.Elf.Corpus.SqliteTranslationRecord

open Silmaril.Formats.Dasl.TranslationRecord
open Silmaril.Elf.TranslationRecord (Invocation)

theorem export_encodes : wireEncode? record = some exportWire :=
  Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord.export_encodes

theorem export_decodes : wireDecode? exportWire = some record :=
  Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord.export_decodes

theorem checked : checkWire checker manifest exportWire = some record :=
  Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord.checked

/-- The pinned GCC `-Og` ELF binds `sqlite3_threadsafe`'s exact bytes in a
read-only executable `PT_LOAD` segment. -/
theorem threadsafe_codeAt :
    Silmaril.Elf.Link.ElfBind.CodeAt Corpus.SqliteBufferLeaves.Og.file threadsafeDecl.extent.va.toNat
      (Elf.TranslationRecord.code threadsafeDecl) :=
  Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord.threadsafe_codeAt

/-- Both rows replay in the sequential model with the specified ELF identity
and an admitted runtime invocation for each row. -/
theorem replay (invoke : Decl → Invocation) (digest : DigestMatches) (memory : (machine invoke).MemoryReady) :
    (machine invoke).Valid record :=
  Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord.replay invoke digest memory

end Silmaril.Elf.Corpus.SqliteTranslationRecord
