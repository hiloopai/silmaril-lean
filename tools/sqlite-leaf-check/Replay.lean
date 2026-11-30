module

import Silmaril.Elf.Corpus.SqliteLeaves.Artifact.Thms
import Silmaril.Data.IncludeBytes.Kernel

/- Copied beside the SHA-256-checked artifact by check.sh. The script appends
   closed applications of fileEntry_of_kbytes and checkedReplay below. -/
namespace SqliteLeafReplay

open Silmaril Silmaril.Elf Silmaril.Elf.Corpus.SqliteLeaves
open Silmaril.X86 (Word MState)
open Silmaril.X86.Ext (Returns)

noncomputable def raw : ByteArray := include_bytes "artifact.so"
kbytes_def K of_include raw

noncomputable abbrev file := blobOf ⟨raw⟩

theorem checkedReplay (p : Profile) (e : Entry) (off : Nat)
    (accepted : accepts p e (approved p e) e.code = true)
    (placed : FileEntry file p e 0 off) {m : MState} {exit : Word}
    (mapped : MappedFromFile file off e.code.length m (BitVec.ofNat 64 (e.address p)))
    (rip : m.core.rip = BitVec.ofNat 64 (e.address p))
    (call : CallReady m exit) : Returns exit m (e.final m exit) := by
  exact replay (base := 0) (approved p e) e.code accepted placed
    (by simpa using mapped) (by simpa using rip) call

end SqliteLeafReplay
