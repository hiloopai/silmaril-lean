module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Scan.Defs
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.Thms
import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Thms

/-! Proof that the scan's instruction table is the decode of the pinned file's bytes
(`Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Scan.Thms.code_pinned`). -/

public section

namespace Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.Elf Silmaril.Elf.Staged.Reader Silmaril.Elf.Staged.Pinned.GlibcLibc
open Silmaril.X86
open Silmaril.Libc.Ptmalloc.ReusedArena.Pinned

theorem code_pinned {off : Nat} {p : Atomic9.Instr × Nat} (h : scanCode off = some p) :
    ∃ start bytes, CodeAt F start bytes ∧ start ≤ off ∧ off - start + p.2 ≤ bytes.length ∧
      Atomic9.decode (bytes.drop (off - start)) = some p := by
  unfold scanCode at h
  split at h <;> cases h
  all_goals first
    | exact ⟨headAddr, headBytes, head_code, by decide, by decide, by decide +kernel⟩
    | exact ⟨stepAddr, stepBytes, step_code, by decide, by decide, by decide +kernel⟩
    | exact ⟨avoidAddr, avoidBytes, avoid_code, by decide, by decide, by decide +kernel⟩
    | exact ⟨skipAddr, skipBytes, skip_code, by decide, by decide, by decide +kernel⟩

end Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned
