module

public import Silmaril.Elf.Corpus.SqliteBuildQueries.Context.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context.Answers

/-! # Answers to the contextual build-query problems

`sqlite3_libversion_number` and `sqlite3_threadsafe` in the canonical SQLite
3.54.1 shared object. The source projection, the code bytes and the run of the
actual elaboration were already proved. This module proves the remaining
contextual obligation:

* the Core run from `Context.prepare` is forced, ends normally, and passes a
  final state with `SQLITE_VERSION_NUMBER` or `SQLITE_THREADSAFE` and the
  entry's allocations, bytes, dead objects and output; `cbv` checks it;
* every System V call of the `-O2` body, `mov eax, imm32; ret`, reaches one
  first return on `Open.isa` with the same `int` in EAX, the ABI restored and
  memory unchanged.

The machine facts are about the handwritten `X86.Ext` model under `Open.isa`,
and the source facts about the Cerberus Core semantics in this library.
-/

public section

namespace Silmaril.Elf.Corpus.SqliteBuildQueries.Context

/-- The getter's C function elaborates to the selected Core procedure. -/
theorem elaborates (g : Getter) :
    Silmaril.Project.Shapes.C.ElaboratesWith Source.inputs Source.ail g.name
      (Source.Elaboration.function g) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context.elaborates g

/-- The getter's Core procedure and placement meet the contextual obligation. -/
theorem obligation (g : Getter) :
    Silmaril.Project.Shapes.Contextual.Obligation (Source.Elaboration.function g)
      Silmaril.X86.Open.isa (placement g) (context g) :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context.obligation g

@[solves "silmaril.corpus.sqlite.libversion_number.contextual"]
theorem versionNumber_holds : Task.versionNumber :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context.holds .versionNumber

@[solves "silmaril.corpus.sqlite.threadsafe.contextual"]
theorem threadsafe_holds : Task.threadsafe :=
  Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context.holds .threadsafe

end Silmaril.Elf.Corpus.SqliteBuildQueries.Context
