module

public import Silmaril.Elf.Link.Storeld.Example.Root.Defs

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Example.Root

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.DynElf.Elf (Phdr)

theorem wf : checkStoreldWf rootFile = true := by decide +kernel

private theorem stub_valid : rootStub.Valid rootImage rootFile := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  let rx : Phdr := ⟨1, 5, 0, 0, 0x411, 0x411⟩
  exact ⟨rx, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem verified : rootComponent.Verified rootFile noScratch := by
  intro off entry s pc _ _ pre
  have ex : rootImage.exports = [] := by decide +kernel
  have offset : off = codeOffset := by
    rcases entry with ⟨e, he, _⟩ | ⟨_, h⟩
    · simp [ex] at he
    · exact h
  subst off
  exact .invoke rootStub stub_valid pc pre (fun _ post _ _ _ _ _ => .done post)

end Silmaril.Proofs.Elf.Link.Storeld.Example.Root
