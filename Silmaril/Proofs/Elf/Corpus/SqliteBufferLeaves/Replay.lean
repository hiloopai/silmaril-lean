module

public import Silmaril.Elf.Corpus.SqliteBufferLeaves.Defs
public import Silmaril.Elf.Staged.Reader.Defs
import Silmaril.Elf.BufferLeaf.Thms
import Silmaril.Elf.Link.ElfBind.Thms
import Silmaril.Elf.Staged.Reader.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteBufferLeaves

open Silmaril.Elf.BufferLeaf
open Silmaril.Elf.Link
open Silmaril.Elf.Staged.Reader
open Silmaril.Elf.Corpus.SqliteBufferLeaves

theorem og_get4 : Verified Og.file Og.get4 .get4 :=
  check_sound (sub_kbytes Og.bytes.wf_true Og.bytes.toByteArray_eq) (by decide +kernel)

theorem og_put4 : Verified Og.file Og.put4 .put4 :=
  check_sound (sub_kbytes Og.bytes.wf_true Og.bytes.toByteArray_eq) (by decide +kernel)

theorem og_placement_zero : ElfBind.Placement Og.file 0 :=
  ElfBind.placement_of_rd (DynElf.Rd.run_mono
    (sub_kbytes Og.bytes.wf_true Og.bytes.toByteArray_eq) _ _ (by decide +kernel))

theorem og_eager_relocs : Silmaril.Elf.Exe.NoTextRelD Og.file false :=
  eagerRelocs_sound (sub_kbytes Og.bytes.wf_true Og.bytes.toByteArray_eq) (by decide +kernel)

theorem o0_get4_layout : Layout O0.file O0.get4 :=
  layout_sound (sub_kbytes O0.bytes.wf_true O0.bytes.toByteArray_eq) (by decide +kernel)

theorem o0_get4_rejected : check (kread O0.bytes) O0.get4 .get4 = false := by decide +kernel

theorem og_bad_entry :
    checkLayout (kread Og.bytes) { Og.get4 with address := Og.get4.address + 1 } = false := by
  decide +kernel

theorem og_bad_code :
    checkLayout (kread Og.bytes) { Og.get4 with code := Og.get4.code.set 2 0x90 } = false := by
  decide +kernel

theorem wrong_rule : check (kread Og.bytes) Og.get4 .put4 = false := by decide +kernel

end Silmaril.Proofs.Elf.Corpus.SqliteBufferLeaves
