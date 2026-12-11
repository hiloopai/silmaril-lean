module

public import Silmaril.Elf.Corpus.SqliteVarintLen.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteVarintLen.Execution

public section

namespace Silmaril.Elf.Corpus.SqliteVarintLen

theorem gcc : Correct gccObject gccScratch 32 := Proofs.Elf.Corpus.SqliteVarintLen.gcc

theorem clang : Correct clangObject clangScratch 51 := Proofs.Elf.Corpus.SqliteVarintLen.clang

end Silmaril.Elf.Corpus.SqliteVarintLen
