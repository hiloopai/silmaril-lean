module

public import Silmaril.Elf.Link.Storeld.Format.Defs

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld

open Silmaril.Elf.Link.Storeld
open Silmaril.X86.Link (Blob)

theorem check_sound {b : Blob} (h : checkStoreldWf b = true) : StoreldWf b := by
  unfold checkStoreldWf at h
  split at h
  · contradiction
  · exact ⟨_, by assumption, of_decide_eq_true h⟩

end Silmaril.Proofs.Elf.Link.Storeld
