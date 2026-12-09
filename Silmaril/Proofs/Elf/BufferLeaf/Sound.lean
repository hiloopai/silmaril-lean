module

public import Silmaril.Elf.BufferLeaf.Defs
import Silmaril.Elf.Link.ElfBind.Thms
import Silmaril.Elf.Exe.Thms
import Silmaril.X86.BufferLeaf.Thms

public section

namespace Silmaril.Proofs.Elf.BufferLeaf

open Silmaril.Elf
open Silmaril.Elf.BufferLeaf
open Silmaril.Elf.Link
open Silmaril.Process (Memory)
open Silmaril.X86 (MState Word)
open Silmaril.X86.BufferLeaf (Rule Entry Effect Object)
open Silmaril.X86.Link (Blob)

theorem layout_sound {read : Check.Src} {file : Blob} {f : Function}
    (sub : Check.Sub read file) (accepted : checkLayout read f = true) : Layout file f := by
  simp only [checkLayout, Bool.and_eq_true, beq_iff_eq] at accepted
  exact ⟨DynElf.Rd.run_mono sub _ _ accepted.1, DynElf.Rd.run_mono sub _ _ accepted.2⟩

theorem check_sound {read : Check.Src} {file : Blob} {f : Function} {rule : Rule}
    (sub : Check.Sub read file) (accepted : check read f rule = true) : Verified file f rule := by
  rw [check, Bool.and_eq_true] at accepted
  exact ⟨layout_sound sub accepted.1, Silmaril.X86.BufferLeaf.checkObject_sound accepted.2⟩

theorem eagerRelocs_sound {read : Check.Src} {file : Blob}
    (sub : Check.Sub read file) (accepted : checkEagerRelocs read = true) :
    Exe.NoTextRelD file false := by
  unfold checkEagerRelocs at accepted
  cases hi : DynElf.Elf.dynInfo.run read with
  | none => simp [hi] at accepted
  | some i =>
    simp only [hi] at accepted
    cases hr : (DynElf.Elf.relas i).run read with
    | none => simp [hr] at accepted
    | some tables =>
      simp only [hr] at accepted
      have info : Dyn.finfo file = some i := DynElf.Rd.run_mono sub _ _ hi
      have relocs : Dyn.frun file (DynElf.Elf.relas i) = some tables := DynElf.Rd.run_mono sub _ _ hr
      apply Exe.noTextRelD_of_check
      obtain ⟨a, j⟩ := tables
      simpa [Exe.noTextRel, info, Exe.slotPositions, relocs] using accepted

theorem bindObject {file : Blob} {f : Function} {base : Word} {memory : Memory}
    (layout : Layout file f) (placement : ElfBind.Placement file base)
    (loaded : ElfBind.RoLoaded file base memory) :
    f.toObject.BoundAt (base + BitVec.ofNat 64 f.address) memory := by
  refine ⟨?_, ?_⟩
  · simp [Function.toObject, Object.entry]
  · simpa [Function.toObject, Object.entry, Silmaril.X86.Ext.Loaded] using
      (ElfBind.code_loaded layout.code placement loaded).1

theorem bindObject_of_exeLoaded {file : Blob} {fs : List Blob} {f : Function}
    {base : Word} {bs : List Word} {ifn : Word → Option Word} {lazy : Bool} {res : Word}
    {memory : Memory} (layout : Layout file f) (placement : ElfBind.Placement file base)
    (noTextRel : Exe.NoTextRelD file lazy)
    (loaded : Dyn.ExeLoaded (file :: fs) (base :: bs) ifn lazy res memory) :
    f.toObject.BoundAt (base + BitVec.ofNat 64 f.address) memory :=
  bindObject layout placement (Exe.roLoaded_of_exeLoaded placement noTextRel loaded)

theorem execute {file : Blob} {f : Function} {rule : Rule} {base exit : Word} {m : MState}
    (verified : Verified file f rule) (placement : ElfBind.Placement file base)
    (loaded : ElfBind.RoLoaded file base m.memory)
    (entered : Entry m (base + BitVec.ofNat 64 f.address) exit) :
    Effect rule (base + BitVec.ofNat 64 f.address) f.code m exit := by
  have binding := bindObject verified.layout placement loaded
  have entered' : Entry m (f.toObject.entry (base + BitVec.ofNat 64 f.address)) exit := by
    simpa [Function.toObject, Object.entry] using entered
  have effect := verified.correct _ m binding
  simpa [Function.toObject, Object.entry] using effect exit entered'

theorem execute_of_exeLoaded {file : Blob} {fs : List Blob} {f : Function} {rule : Rule}
    {base exit : Word} {bs : List Word} {ifn : Word → Option Word} {lazy : Bool} {res : Word}
    {m : MState} (verified : Verified file f rule) (placement : ElfBind.Placement file base)
    (noTextRel : Exe.NoTextRelD file lazy)
    (loaded : Dyn.ExeLoaded (file :: fs) (base :: bs) ifn lazy res m.memory)
    (entered : Entry m (base + BitVec.ofNat 64 f.address) exit) :
    Effect rule (base + BitVec.ofNat 64 f.address) f.code m exit :=
  execute verified placement (Exe.roLoaded_of_exeLoaded placement noTextRel loaded) entered

end Silmaril.Proofs.Elf.BufferLeaf
