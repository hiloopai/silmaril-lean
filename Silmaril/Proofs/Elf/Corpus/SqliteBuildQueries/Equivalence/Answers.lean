module

public import Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.Leaves

/-! The placements of the seven build-query problems implement their constants:
the `-O0` bodies inside the saved-RBP frame, the `-O2` bodies without a frame. -/

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence

open Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence
open Silmaril.Project.Shapes.SysV (Implements)

theorem defaultO0Version_implements :
    Implements Silmaril.X86.Open.isa defaultO0Version signature 8 (meaning 3054001) :=
  framed_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (setsEax_movI32 _) (by decide)

theorem defaultO0Threadsafe_implements :
    Implements Silmaril.X86.Open.isa defaultO0Threadsafe signature 8 (meaning 1) :=
  framed_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (setsEax_movI32 _) (by decide)

theorem smallO0Threadsafe_implements :
    Implements Silmaril.X86.Open.isa smallO0Threadsafe signature 8 (meaning 0) :=
  framed_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (setsEax_movI32 _) (by decide)

theorem priorO0Threadsafe_implements :
    Implements Silmaril.X86.Open.isa priorO0Threadsafe signature 8 (meaning 1) :=
  framed_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (setsEax_movI32 _) (by decide)

theorem defaultO2Version_implements :
    Implements Silmaril.X86.Open.isa defaultO2Version signature 0 (meaning 3054001) :=
  flat_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (setsEax_movI32 _)
    (by decide)

theorem defaultO2Threadsafe_implements :
    Implements Silmaril.X86.Open.isa defaultO2Threadsafe signature 0 (meaning 1) :=
  flat_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (setsEax_movI32 _)
    (by decide)

theorem defaultStrippedVersion_implements :
    Implements Silmaril.X86.Open.isa defaultStrippedVersion signature 0 (meaning 3054001) :=
  flat_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (setsEax_movI32 _)
    (by decide)

theorem defaultStrippedThreadsafe_implements :
    Implements Silmaril.X86.Open.isa defaultStrippedThreadsafe signature 0 (meaning 1) :=
  flat_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (setsEax_movI32 _)
    (by decide)

theorem smallO2Version_implements :
    Implements Silmaril.X86.Open.isa smallO2Version signature 0 (meaning 3054001) :=
  flat_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel) (setsEax_movI32 _)
    (by decide)

theorem smallO2Threadsafe_implements :
    Implements Silmaril.X86.Open.isa smallO2Threadsafe signature 0 (meaning 0) :=
  flat_implements (n := 2) rfl rfl (by decide +kernel) (by decide +kernel) setsEax_xor (by decide)

end Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence
