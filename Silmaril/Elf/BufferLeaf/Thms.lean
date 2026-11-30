module

public import Silmaril.Elf.BufferLeaf.Defs
import Silmaril.Proofs.Elf.BufferLeaf.Sound

@[expose] public section

namespace Silmaril.Elf.BufferLeaf

open Silmaril.Elf.Link
open Silmaril.X86 (MState Word)
open Silmaril.X86.BufferLeaf (Rule Entry Effect)
open Silmaril.X86.Link (Blob)

theorem layout_sound {read : Check.Src} {file : Blob} {f : Function}
    (sub : Check.Sub read file) (accepted : checkLayout read f = true) : Layout file f :=
  Silmaril.Proofs.Elf.BufferLeaf.layout_sound sub accepted

theorem check_sound {read : Check.Src} {file : Blob} {f : Function} {rule : Rule}
    (sub : Check.Sub read file) (accepted : check read f rule = true) : Verified file f rule :=
  Silmaril.Proofs.Elf.BufferLeaf.check_sound sub accepted

/-- Execute the checked rule from the named entry at any valid load bias
with its read-only segments mapped as specified by the ELF model. -/
theorem Verified.execute {file : Blob} {f : Function} {rule : Rule} {base exit : Word} {m : MState}
    (verified : Verified file f rule) (placement : ElfBind.Placement file base)
    (loaded : ElfBind.RoLoaded file base m.memory)
    (entered : Entry m (base + BitVec.ofNat 64 f.address) exit) :
    Effect rule (base + BitVec.ofNat 64 f.address) f.code m exit :=
  Silmaril.Proofs.Elf.BufferLeaf.execute verified placement loaded entered

end Silmaril.Elf.BufferLeaf
