module

public import Silmaril.Elf.BufferLeaf.Defs
import Silmaril.Proofs.Elf.BufferLeaf.Sound

@[expose] public section

namespace Silmaril.Elf.BufferLeaf

open Silmaril.Elf.Link
open Silmaril.Process (Memory)
open Silmaril.X86 (MState Word)
open Silmaril.X86.BufferLeaf (Rule Entry Effect)
open Silmaril.X86.Link (Blob)

theorem layout_sound {read : Check.Src} {file : Blob} {f : Function}
    (sub : Check.Sub read file) (accepted : checkLayout read f = true) : Layout file f :=
  Silmaril.Proofs.Elf.BufferLeaf.layout_sound sub accepted

theorem check_sound {read : Check.Src} {file : Blob} {f : Function} {rule : Rule}
    (sub : Check.Sub read file) (accepted : check read f rule = true) : Verified file f rule :=
  Silmaril.Proofs.Elf.BufferLeaf.check_sound sub accepted

/-- Recover the upstream relocation fact from the byte-oracle check. -/
theorem eagerRelocs_sound {read : Check.Src} {file : Blob}
    (sub : Check.Sub read file) (accepted : checkEagerRelocs read = true) :
    Exe.NoTextRelD file false :=
  Silmaril.Proofs.Elf.BufferLeaf.eagerRelocs_sound sub accepted

/-- Turn checked upstream provenance and runtime placement into a downstream binding. -/
theorem Layout.bindObject {file : Blob} {f : Function} {base : Word} {memory : Memory}
    (layout : Layout file f) (placement : ElfBind.Placement file base)
    (loaded : ElfBind.RoLoaded file base memory) :
    f.toObject.BoundAt (base + BitVec.ofNat 64 f.address) memory :=
  Silmaril.Proofs.Elf.BufferLeaf.bindObject layout placement loaded

/-- Turn checked upstream provenance, no-text-relocations and dynamic loader state
into a downstream object binding, discharging `RoLoaded` via `Exe.roLoaded_of_exeLoaded`. -/
theorem Layout.bindObject_of_exeLoaded {file : Blob} {fs : List Blob} {f : Function}
    {base : Word} {bs : List Word} {ifn : Word → Option Word} {lazy : Bool} {res : Word}
    {memory : Memory} (layout : Layout file f) (placement : ElfBind.Placement file base)
    (noTextRel : Exe.NoTextRelD file lazy)
    (loaded : Dyn.ExeLoaded (file :: fs) (base :: bs) ifn lazy res memory) :
    f.toObject.BoundAt (base + BitVec.ofNat 64 f.address) memory :=
  Silmaril.Proofs.Elf.BufferLeaf.bindObject_of_exeLoaded layout placement noTextRel loaded

/-- Execute the checked rule from the named entry at any valid load bias
with its read-only segments mapped as specified by the ELF model. -/
theorem Verified.execute {file : Blob} {f : Function} {rule : Rule} {base exit : Word} {m : MState}
    (verified : Verified file f rule) (placement : ElfBind.Placement file base)
    (loaded : ElfBind.RoLoaded file base m.memory)
    (entered : Entry m (base + BitVec.ofNat 64 f.address) exit) :
    Effect rule (base + BitVec.ofNat 64 f.address) f.code m exit :=
  Silmaril.Proofs.Elf.BufferLeaf.execute verified placement loaded entered

/-- Execute the checked rule directly from the dynamic loader relation `Dyn.ExeLoaded`
when no loader write touches a read-only segment (`Exe.NoTextRelD`). -/
theorem Verified.execute_of_exeLoaded {file : Blob} {fs : List Blob} {f : Function} {rule : Rule}
    {base exit : Word} {bs : List Word} {ifn : Word → Option Word} {lazy : Bool} {res : Word}
    {m : MState} (verified : Verified file f rule) (placement : ElfBind.Placement file base)
    (noTextRel : Exe.NoTextRelD file lazy)
    (loaded : Dyn.ExeLoaded (file :: fs) (base :: bs) ifn lazy res m.memory)
    (entered : Entry m (base + BitVec.ofNat 64 f.address) exit) :
    Effect rule (base + BitVec.ofNat 64 f.address) f.code m exit :=
  Silmaril.Proofs.Elf.BufferLeaf.execute_of_exeLoaded verified placement noTextRel loaded entered

end Silmaril.Elf.BufferLeaf
