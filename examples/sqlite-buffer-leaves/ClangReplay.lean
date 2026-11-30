module

import Silmaril.Data.IncludeBytes.Kernel
import Silmaril.Elf.BufferLeaf.Thms
import Silmaril.Elf.Staged.Reader.Thms
import Lean

/-! Optional replay of both rules against the Clang build made by `replay.sh`. -/

open Silmaril.Elf
open Silmaril.Elf.BufferLeaf
open Silmaril.Elf.Staged.Reader
open Silmaril.X86.BufferLeaf (Rule)

noncomputable def raw : ByteArray :=
  include_bytes "../../.lake/sqlite-buffer-leaves/clang-O2-no-inline/libsqlite3.so"

kbytes_def bytes of_include raw

noncomputable abbrev file := blobOf ⟨raw⟩

def clangGet : Function :=
  ⟨"sqlite3Get4byte".toList.map Char.toNat, 204, 0x227f0, Rule.get4.bytes⟩

def clangPut : Function :=
  ⟨"sqlite3Put4byte".toList.map Char.toNat, 209, 0x22d10, Rule.put4.bytes⟩

theorem clang_get4 : Verified file clangGet .get4 :=
  check_sound (sub_kbytes bytes.wf_true bytes.toByteArray_eq) (by decide +kernel)

theorem clang_put4 : Verified file clangPut .put4 :=
  check_sound (sub_kbytes bytes.wf_true bytes.toByteArray_eq) (by decide +kernel)

theorem clang_eager_relocs : Exe.NoTextRelD file false :=
  eagerRelocs_sound (sub_kbytes bytes.wf_true bytes.toByteArray_eq) (by decide +kernel)

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [``clang_get4, ``clang_put4, ``clang_eager_relocs] do
    let axioms ← Lean.collectAxioms declaration
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
    Lean.logInfo m!"{declaration} passed the axiom audit"
