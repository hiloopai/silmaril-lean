module

public import Silmaril.Elf.BufferLeaf.Defs
import Silmaril.Elf.Link.ElfBind.Thms
import Silmaril.X86.BufferLeaf.Thms

public section

namespace Silmaril.Proofs.Elf.BufferLeaf

open Silmaril.Elf
open Silmaril.Elf.BufferLeaf
open Silmaril.Elf.Link
open Silmaril.X86 (MState Word)
open Silmaril.X86.BufferLeaf (Rule Entry Effect)
open Silmaril.X86.Link (Blob)

theorem layout_sound {read : Check.Src} {file : Blob} {f : Function}
    (sub : Check.Sub read file) (accepted : checkLayout read f = true) : Layout file f := by
  simp only [checkLayout, Bool.and_eq_true, beq_iff_eq] at accepted
  exact ⟨DynElf.Rd.run_mono sub _ _ accepted.1, DynElf.Rd.run_mono sub _ _ accepted.2⟩

theorem check_sound {read : Check.Src} {file : Blob} {f : Function} {rule : Rule}
    (sub : Check.Sub read file) (accepted : check read f rule = true) : Verified file f rule := by
  rw [check, Bool.and_eq_true] at accepted
  exact ⟨layout_sound sub accepted.1, fun _ => Silmaril.X86.BufferLeaf.check_sound accepted.2⟩

theorem execute {file : Blob} {f : Function} {rule : Rule} {base exit : Word} {m : MState}
    (verified : Verified file f rule) (placement : ElfBind.Placement file base)
    (loaded : ElfBind.RoLoaded file base m.memory)
    (entered : Entry m (base + BitVec.ofNat 64 f.address) exit) :
    Effect rule (base + BitVec.ofNat 64 f.address) f.code m exit :=
  verified.correct _ m exit (ElfBind.code_loaded verified.layout.code placement loaded).1 entered

end Silmaril.Proofs.Elf.BufferLeaf
