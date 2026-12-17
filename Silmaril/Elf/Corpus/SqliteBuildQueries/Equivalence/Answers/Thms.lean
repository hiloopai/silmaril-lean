module

public import Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.Answers

/-! # Answers to the seven build-query equivalence problems

Each problem of `Equivalence.Defs` asks for the code of both placements in
their ELF files and for each placement to implement the same constant on
`Open.isa`. The `CodeAt` facts are in `Equivalence.Thms`. This module proves
the `SysV.Implements` obligations:

* the `-O0` bodies, `push rbp; mov rbp, rsp; mov eax, imm32; pop rbp; ret`,
  with the eight-byte frame of the saved RBP;
* the `-O2` bodies, `mov eax, imm32; ret` or `xor eax, eax; ret`, with no
  frame.

Every System V call reaches its first return with the constant in EAX, RSP
past the return word, the callee-saved registers restored and memory changed
only in the frame. These are facts about the handwritten `X86.Ext` model under
`Open.isa`, not about hardware.
-/

public section

namespace Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence

open Silmaril.Project.Shapes.SysV (Implements)

/-! ## The placements -/

theorem defaultO0Version_implements :
    Implements Silmaril.X86.Open.isa defaultO0Version signature 8 (meaning 3054001) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.defaultO0Version_implements

theorem defaultO0Threadsafe_implements :
    Implements Silmaril.X86.Open.isa defaultO0Threadsafe signature 8 (meaning 1) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.defaultO0Threadsafe_implements

theorem smallO0Threadsafe_implements :
    Implements Silmaril.X86.Open.isa smallO0Threadsafe signature 8 (meaning 0) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.smallO0Threadsafe_implements

theorem priorO0Threadsafe_implements :
    Implements Silmaril.X86.Open.isa priorO0Threadsafe signature 8 (meaning 1) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.priorO0Threadsafe_implements

theorem defaultO2Version_implements :
    Implements Silmaril.X86.Open.isa defaultO2Version signature 0 (meaning 3054001) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.defaultO2Version_implements

theorem defaultO2Threadsafe_implements :
    Implements Silmaril.X86.Open.isa defaultO2Threadsafe signature 0 (meaning 1) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.defaultO2Threadsafe_implements

theorem defaultStrippedVersion_implements :
    Implements Silmaril.X86.Open.isa defaultStrippedVersion signature 0 (meaning 3054001) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.defaultStrippedVersion_implements

theorem defaultStrippedThreadsafe_implements :
    Implements Silmaril.X86.Open.isa defaultStrippedThreadsafe signature 0 (meaning 1) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.defaultStrippedThreadsafe_implements

theorem smallO2Version_implements :
    Implements Silmaril.X86.Open.isa smallO2Version signature 0 (meaning 3054001) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.smallO2Version_implements

theorem smallO2Threadsafe_implements :
    Implements Silmaril.X86.Open.isa smallO2Threadsafe signature 0 (meaning 0) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.smallO2Threadsafe_implements

/-! ## The problems -/

@[solves "silmaril.corpus.sqlite.equivalence.version_optimization"]
theorem versionOptimization : Task.versionOptimization := by
  unfold Task.versionOptimization statement
  exact ⟨defaultO0Version_at, defaultO2Version_at, defaultO0Version_implements,
    defaultO2Version_implements⟩

@[solves "silmaril.corpus.sqlite.equivalence.threadsafe_optimization"]
theorem threadsafeOptimization : Task.threadsafeOptimization := by
  unfold Task.threadsafeOptimization statement
  exact ⟨defaultO0Threadsafe_at, defaultO2Threadsafe_at, defaultO0Threadsafe_implements,
    defaultO2Threadsafe_implements⟩

@[solves "silmaril.corpus.sqlite.equivalence.version_stripping"]
theorem versionStripping : Task.versionStripping := by
  unfold Task.versionStripping statement
  exact ⟨defaultO2Version_at, defaultStrippedVersion_at, defaultO2Version_implements,
    defaultStrippedVersion_implements⟩

@[solves "silmaril.corpus.sqlite.equivalence.threadsafe_stripping"]
theorem threadsafeStripping : Task.threadsafeStripping := by
  unfold Task.threadsafeStripping statement
  exact ⟨defaultO2Threadsafe_at, defaultStrippedThreadsafe_at, defaultO2Threadsafe_implements,
    defaultStrippedThreadsafe_implements⟩

@[solves "silmaril.corpus.sqlite.equivalence.version_configuration"]
theorem versionConfiguration : Task.versionConfiguration := by
  unfold Task.versionConfiguration statement
  exact ⟨defaultO2Version_at, smallO2Version_at, defaultO2Version_implements,
    smallO2Version_implements⟩

@[solves "silmaril.corpus.sqlite.equivalence.small_threadsafe_optimization"]
theorem smallThreadsafeOptimization : Task.smallThreadsafeOptimization := by
  unfold Task.smallThreadsafeOptimization statement
  exact ⟨smallO0Threadsafe_at, smallO2Threadsafe_at, smallO0Threadsafe_implements,
    smallO2Threadsafe_implements⟩

@[solves "silmaril.corpus.sqlite.equivalence.threadsafe_release"]
theorem threadsafeRelease : Task.threadsafeRelease := by
  unfold Task.threadsafeRelease statement
  exact ⟨priorO0Threadsafe_at, defaultO2Threadsafe_at, priorO0Threadsafe_implements,
    defaultO2Threadsafe_implements⟩

end Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence
