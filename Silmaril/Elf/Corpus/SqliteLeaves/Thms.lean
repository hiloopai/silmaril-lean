module

public import Silmaril.Elf.Corpus.SqliteLeaves.Defs
public import Silmaril.Elf.Staged.Reader.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteLeaves.Run
import Silmaril.Elf.Link.Dyn.Elf.Thms

public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.X86 (Byte Word MState)
open Silmaril.X86.Ext (Loaded Returns)
open Silmaril.X86.Link (Blob)
open Silmaril.Elf.Link.DynElf (Rd blobRead)
open Silmaril.Elf.Staged.Reader (kread sub_kbytes)

/-- Kernel reads of the included bytes establish the checked file entry. -/
theorem fileEntry_of_kbytes {k : KBytes} (wf : k.wf = true) {raw : ByteArray}
    (same : k.toByteArray = raw) {p : Profile} {e : Entry} {base off : Nat}
    (placement : (placementReader p e base).run (kread k) = some off)
    (bytes : kread k off e.code.length = some (Blob.valueLE e.code)) :
    FileEntry (blobOf ⟨raw⟩) p e base off :=
  ⟨Rd.run_mono (sub_kbytes wf same) _ _ placement, sub_kbytes wf same _ _ _ bytes⟩

/-- Execution of the selected byte template from entry through its first return. -/
theorem template_returns (e : Entry) {exit base : Word} {m : MState}
    (loaded : Loaded m.memory base e.code) (rip : m.core.rip = base)
    (call : CallReady m exit) : Returns exit m (e.final m exit) :=
  template_sound e loaded rip call

/-- Successful replay yields the exact final state, with the runtime code
related to bytes read from the checked on-disk ELF placement. -/
theorem replay {file : Blob} {p : Profile} {e : Entry} {off : Nat} {base exit : Word}
    {m : MState} (row : Candidate) (code : List Byte)
    (accepted : accepts p e row code = true)
    (fileEntry : FileEntry file p e base.toNat off)
    (mapped : MappedFromFile file off code.length m (base + BitVec.ofNat 64 (e.address p)))
    (rip : m.core.rip = base + BitVec.ofNat 64 (e.address p))
    (call : CallReady m exit) : Returns exit m (e.final m exit) :=
  replay_sound row code accepted fileEntry mapped rip call

/-- Decode the entire rounding span and validate its projected bitvector expression. -/
theorem roundup_lift :
    liftRoundup Entry.memRoundup.code = some ⟨7, 0xfffffff8⟩ := by decide +kernel

/-- Symbolic bit normalization checks the projected expression for every input. -/
theorem roundup_normalizes (x : BitVec 32) :
    (RoundupExpr.mk 7 0xfffffff8).eval x = roundup8 x :=
  normalize_roundup x

/-- For nonnegative signed sizes through INT_MAX - 7 inclusive, the returned
signed value is the least multiple of eight at or above the requested size. -/
theorem roundup8_toInt (x : BitVec 32) (h : x.toNat ≤ 2147483640) :
    (roundup8 x).toInt = (8 * ((x.toNat + 7) / 8) : Nat) :=
  signed_roundup x h

end Silmaril.Elf.Corpus.SqliteLeaves
