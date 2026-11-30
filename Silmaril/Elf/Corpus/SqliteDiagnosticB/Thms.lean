module

public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB
import Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB.Downstream

/-! # Kernel-checked first returns and results for the diagnostic leaves -/

public section

namespace Silmaril.Elf.Corpus.SqliteDiagnosticB

/-- Map the observed evaluator result to the C contract without changing the checked run. -/
theorem Correct.of_eval {n : Nat} {f : Silmaril.X86.PureLeaf.FunctionObject}
    {domain : BitVec 32 → Prop} {eval spec : BitVec 32 → BitVec n} {bound : Nat}
    (image : Correct f (fun _ => True) eval bound)
    (downstream : ∀ x, domain x → eval x = spec x) : Correct f domain spec bound := by
  intro _ m _ mapped call h
  obtain ⟨steps, s, bounded, saved, value, trace⟩ := image mapped call trivial
  exact ⟨steps, s, bounded, saved, value.trans (downstream _ h), trace⟩

/-- The shared proof of the signed C result after normalizing either machine body. -/
theorem absEval_sound (x : BitVec 32) : absEval x = abs32 x :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.absEval_sound x

/-- The shared proof of the ASCII digit result, on the source domain. -/
theorem hexEval_sound (x : BitVec 32) (h : isHex x) : hexEval x = hexDigit x :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.hexEval_sound x h

/-- The shared proof that the bit window implements LP64 arithmetic and division. -/
theorem walEval_sound (x : BitVec 32) : walEval x = framePage x :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.walEval_sound x

theorem absGcc_validates : Correct absGccObject (fun _ => True) absEval 9 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.absGcc_validates

theorem absClang_validates : Correct absClangObject (fun _ => True) absEval 7 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.absClang_validates

theorem hexGcc_validates : Correct hexGccObject (fun _ => True) hexEval 7 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.hexGcc_validates

theorem hexClang_validates : Correct hexClangObject (fun _ => True) hexEval 7 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.hexClang_validates

theorem walGcc_validates : Correct walGccObject (fun _ => True) walEval 4 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.walGcc_validates

theorem walClang_validates : Correct walClangObject (fun _ => True) walEval 5 :=
  Proofs.Elf.Corpus.SqliteDiagnosticB.walClang_validates

theorem absGcc : Correct absGccObject (fun _ => True) abs32 9 :=
  absGcc_validates.of_eval (domain := fun _ => True) (fun x _ => absEval_sound x)

theorem absClang : Correct absClangObject (fun _ => True) abs32 7 :=
  absClang_validates.of_eval (domain := fun _ => True) (fun x _ => absEval_sound x)

theorem hexGcc : Correct hexGccObject isHex hexDigit 7 :=
  hexGcc_validates.of_eval hexEval_sound

theorem hexClang : Correct hexClangObject isHex hexDigit 7 :=
  hexClang_validates.of_eval hexEval_sound

theorem walGcc : Correct walGccObject (fun _ => True) framePage 4 :=
  walGcc_validates.of_eval (domain := fun _ => True) (fun x _ => walEval_sound x)

theorem walClang : Correct walClangObject (fun _ => True) framePage 5 :=
  walClang_validates.of_eval (domain := fun _ => True) (fun x _ => walEval_sound x)

end Silmaril.Elf.Corpus.SqliteDiagnosticB
