module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Image.Defs
public import Silmaril.Elf.Link.ElfBind.Thms
public import Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So.Bytes
public import Silmaril.Elf.Staged.Reader.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Link
open Silmaril.Elf.Corpus.SqliteSelectConst.Image
open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So (F K)
open Silmaril.Elf.Staged.Reader (kread sub_kbytes)
open Silmaril.X86.Link (Blob)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem text_check : ∀ i : Fin text.length,
    (ElfBind.codeRead (text.get i).address (text.get i).bytes.length).run (kread K) =
      some (Blob.valueLE (text.get i).bytes) := by decide +kernel

theorem text_code {s : Span} (h : s ∈ text) : ElfBind.CodeAt F s.address s.bytes := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  exact DynElf.Rd.run_mono (sub_kbytes K.wf_true K.toByteArray_eq) _ _ (text_check i)

theorem text_loaded {memory : Silmaril.Process.Memory} (placement : ElfBind.Placement F 0)
    (loaded : ElfBind.RoLoaded F 0 memory) {s : Span} (member : s ∈ text) :
    memory.fetchBytes s.address s.bytes.length = some s.bytes := by
  obtain ⟨fetch, address, _⟩ := ElfBind.code_loaded (text_code member) placement loaded
  rw [address] at fetch
  simpa using fetch

private theorem dispatch_check : ∀ i : Fin dispatch.length,
    kread K (dispatch.get i).address (dispatch.get i).width = some (dispatch.get i).contents ∧
    0xe3000 ≤ (dispatch.get i).address ∧ (dispatch.get i).address + (dispatch.get i).width ≤ 0x10ba18 :=
  by decide +kernel

private def readOnly : DynElf.Elf.Phdr := ⟨1, 4, 0xe3000, 0xe3000, 0x28a18, 0x28a18⟩

private theorem readOnly_present :
    ∃ phs, ElfBind.phdrsOf F = some phs ∧ readOnly ∈ phs := by
  let phs := (DynElf.Elf.phdrs.run (kread K)).getD []
  have h : DynElf.Elf.phdrs.run (kread K) = some phs ∧ readOnly ∈ phs := by decide +kernel
  exact ⟨phs, DynElf.Rd.run_mono (sub_kbytes K.wf_true K.toByteArray_eq) _ _ h.1, h.2⟩

theorem dispatch_loaded {m : Silmaril.Process.Memory} (loaded : ElfBind.RoLoaded F 0 m)
    {s : Span} (member : s ∈ dispatch) :
    m.readBytes s.address s.width = some s.bytes := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  obtain ⟨phs, headers, present⟩ := readOnly_present
  obtain ⟨bytes, lo, hi⟩ := dispatch_check i
  have read := (loaded phs headers readOnly present rfl rfl _ _ _
    lo hi (sub_kbytes K.wf_true K.toByteArray_eq _ _ _ bytes)).1 rfl
  have address : (0 : Silmaril.X86.Word).toNat + readOnly.vaddr +
      ((dispatch.get i).address - readOnly.off) = (dispatch.get i).address := by
    change 0 + 0xe3000 + (_ - 0xe3000) = _
    omega
  rw [address] at read
  exact read

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
