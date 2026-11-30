module

public import Silmaril.Elf.Corpus.SqliteLeaves.Artifact.Thms
public import Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So.Bytes

public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So (F K)
open Silmaril.X86 (Word MState)
open Silmaril.X86.Ext (Returns)

/-- At zero load bias the corpus object's file offsets equal the selected
virtual addresses. The kernel checks each symbol, placement and exact span. -/
theorem corpus_fileEntry (e : Entry) : FileEntry F .corpusGccO2 e 0 (e.address .corpusGccO2) := by
  cases e <;>
    exact fileEntry_of_kbytes K.wf_true K.toByteArray_eq (by decide +kernel) (by decide +kernel)

/-- The pinned corpus ELF realizes the leaf contract for every state with the
checked entry mapped at zero load bias and a valid SysV return slot. -/
theorem corpus_returns (e : Entry) (row : Candidate) {m : MState} {exit : Word}
    (accepted : accepts .corpusGccO2 e row e.code = true)
    (mapped : MappedFromFile F (e.address .corpusGccO2) e.code.length m
      (BitVec.ofNat 64 (e.address .corpusGccO2)))
    (rip : m.core.rip = BitVec.ofNat 64 (e.address .corpusGccO2))
    (call : CallReady m exit) : Returns exit m (e.final m exit) :=
  replay (base := 0) row e.code accepted (corpus_fileEntry e)
    (by simpa using mapped) (by simpa using rip) call

end Silmaril.Elf.Corpus.SqliteLeaves
