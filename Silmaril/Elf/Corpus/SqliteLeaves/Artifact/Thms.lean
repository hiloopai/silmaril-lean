module

public import Silmaril.Elf.Corpus.SqliteLeaves.Artifact.Defs
public import Silmaril.Elf.Corpus.SqliteLeaves.Thms
public import Silmaril.Elf.Staged.Reader.Thms
import Silmaril.Elf.Link.Dyn.Elf.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteLeaves.Artifact

public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.X86 (Byte Word MState)
open Silmaril.X86.Ext (Returns)
open Silmaril.X86.Link (Blob)
open Silmaril.Elf.Link.DynElf (Rd)
open Silmaril.Elf.Staged.Reader (kread sub_kbytes)

/-- Kernel reads of the included bytes establish the checked file entry. -/
theorem fileEntry_of_kbytes {k : KBytes} (wf : k.wf = true) {raw : ByteArray}
    (same : k.toByteArray = raw) {p : Profile} {e : Entry} {base off : Nat}
    (placement : (placementReader p e base).run (kread k) = some off)
    (bytes : kread k off e.code.length = some (Blob.valueLE e.code)) :
    FileEntry (blobOf ⟨raw⟩) p e base off :=
  ⟨Rd.run_mono (sub_kbytes wf same) _ _ placement, sub_kbytes wf same _ _ _ bytes⟩

/-- Kernel evaluation validates that the pinned dynamic relocations miss the leaf spans. -/
theorem fileRelocations_of_kbytes {k : KBytes} (wf : k.wf = true) {raw : ByteArray}
    (same : k.toByteArray = raw) {p : Profile}
    (checked : (relocationReader p).run (kread k) = some ()) :
    FileRelocations (blobOf ⟨raw⟩) p :=
  Rd.run_mono (sub_kbytes wf same) _ _ checked

/-- The upstream extractor produces the approved bytes and layout from the
checked file origin, independently of any proposed rule or contract. -/
theorem extract_of_fileEntry {file : Blob} {p : Profile} {e : Entry} {base off : Nat}
    (origin : FileEntry file p e base off) (relocations : FileRelocations file p) :
    extractFunction file p e base = some (off, elfFunction p e e.code) :=
  extract_sound origin relocations

/-- End-to-end fixture from a pinned ELF and candidate row to the function checker. -/
theorem replay {file : Blob} {p : Profile} {e : Entry} {off : Nat} {base exit : Word}
    {m : MState} (row : Candidate) (code : List Byte)
    (accepted : accepts p e row code = true)
    (fileEntry : FileEntry file p e base.toNat off)
    (mapped : MappedFromFile file off code.length m (base + BitVec.ofNat 64 (e.address p)))
    (rip : m.core.rip = base + BitVec.ofNat 64 (e.address p))
    (call : CallReady m exit) : Returns exit m (e.final m exit) :=
  replay_sound row code accepted fileEntry mapped rip call

end Silmaril.Elf.Corpus.SqliteLeaves
