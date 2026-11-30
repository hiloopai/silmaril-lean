module

public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB

/-! # Kernel-checked first returns and results for the diagnostic leaves -/

public section

namespace Silmaril.Elf.Corpus.SqliteDiagnosticB

theorem absGcc : Correct absGccObject (fun _ => True) abs32 9 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.absGcc

theorem absClang : Correct absClangObject (fun _ => True) abs32 7 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.absClang

theorem hexGcc : Correct hexGccObject isHex hexDigit 7 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.hexGcc

theorem hexClang : Correct hexClangObject isHex hexDigit 7 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.hexClang

theorem walGcc : Correct walGccObject (fun _ => True) framePage 4 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.walGcc

theorem walClang : Correct walClangObject (fun _ => True) framePage 5 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.walClang

end Silmaril.Elf.Corpus.SqliteDiagnosticB
