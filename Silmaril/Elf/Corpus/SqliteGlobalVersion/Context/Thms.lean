module

public import Silmaril.Elf.Corpus.SqliteGlobalVersion.Context.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context.Answers

/-! # Answer to the global-pointer contextual problem

`sqlite3_libversion` in the canonical SQLite 3.54.1 shared object returns the
address of `sqlite3_version`. Its `-O2` body is
`mov rax, [rip + 0xfb7b1]; ret`, which reads the resolved GOT slot. The code,
version and relocation bytes and the run of the actual elaboration were already
proved. This module proves the remaining contextual obligation for every
caller payload:

* `Initialization.prepare` runs the actual global initializer with the default
  stepper. Every state of that run and of the getter's run has one successor,
  so `cbv` decides both forced runs once for an arbitrary payload. The getter
  is safe and returns the pointer to object 1 at `globalAddress`, leaving the
  memory unchanged but for the current source location;
* every System V call reaches one first return on `Open.isa` with
  `globalAddress` in RAX, the ABI restored and memory unchanged;
* a single machine state with the return word, the code, the GOT slot, the
  version bytes and the payload installed gives every payload a joint entry.

The machine facts are about the handwritten `X86.Ext` model under `Open.isa`,
and the source facts about the Cerberus Core semantics in this library. As the
problem states, they say nothing about the dynamic loader or whole-program
startup.
-/

public section

namespace Silmaril.Elf.Corpus.SqliteGlobalVersion.Context

/-- `sqlite3_libversion` elaborates to the selected Core procedure. -/
theorem elaborates :
    Silmaril.Project.Shapes.C.ElaboratesWith Source.inputs Source.ail "sqlite3_libversion"
      Source.Elaboration.function :=
  Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context.elaborates

/-- The procedure and placement meet the contextual obligation. -/
theorem obligation :
    Silmaril.Project.Shapes.Contextual.Obligation Source.Elaboration.function
      Silmaril.X86.Open.isa placement context :=
  Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context.obligation

@[solves "silmaril.corpus.sqlite.libversion.global-pointer.contextual"]
theorem compilesTo_holds : Task.compilesTo :=
  Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context.holds

end Silmaril.Elf.Corpus.SqliteGlobalVersion.Context
