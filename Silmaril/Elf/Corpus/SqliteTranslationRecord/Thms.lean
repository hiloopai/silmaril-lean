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

/-- Both rows replay in the sequential model with the specified ELF identity
and an admitted runtime invocation for each row. -/
theorem replay (invoke : Decl → Invocation) (digest : DigestMatches) (memory : (machine invoke).MemoryReady) :
    (machine invoke).Valid record :=
  Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord.replay invoke digest memory

end Silmaril.Elf.Corpus.SqliteTranslationRecord
