module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteJulianDay

public section

namespace Silmaril.Elf.Corpus.SqliteJulianDay

open Silmaril.Formats.ELF (Bytes)
open Silmaril.X86 (MState State Word)
open Silmaril.X86.PureLeaf

theorem candidate_checks : checkRegisters object candidate = true :=
  Proofs.Elf.Corpus.SqliteJulianDay.candidate_checks

theorem candidate_result (s : State) :
    (evalRegisterOps candidate s).read .rax = result (s.read .rdi) :=
  Proofs.Elf.Corpus.SqliteJulianDay.candidate_result s

/-- The retained SQLite helper returns the existing iJD admission predicate
for every signed 64-bit RDI input. The only data access is the RET slot read. -/
theorem first_return {raw : Bytes} {sectionBase : Nat} {m : MState} {exit : Word}
    (bound : Bound raw object) (mapped : EntryMapped object sectionBase m)
    (call : CallReady m exit) :
    ∃ final, FirstReturn exit (m.core.read .rsp).toNat 4 m final ∧
      final.core.read .rax = result (m.core.read .rdi) ∧ final.memory = m.memory :=
  Proofs.Elf.Corpus.SqliteJulianDay.first_return bound mapped call

end Silmaril.Elf.Corpus.SqliteJulianDay
