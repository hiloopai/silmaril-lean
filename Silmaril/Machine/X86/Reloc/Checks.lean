module

import Silmaril.Machine.X86.Reloc.Defs
import Silmaril.X86.Linking.Thms

/-! Parse and link with the machine compatibility header loaded first. -/

open Silmaril.Formats.ELF
open Silmaril.X86.Linking

example (raw : List Bytes) (parsed : raw.mapM readObject = some [Checks.caller, Checks.callee]) :
    Relocation.linkBytes raw Checks.layout = some
      [⟨⟨0, 1⟩, 0x1000, 6, 4, #[0x20, 0, 0, 0]⟩, ⟨⟨1, 1⟩, 0x1020, 6, 1, #[0x90]⟩] := by
  rw [Relocation.linkBytes_of_parse parsed]
  exact Checks.succeeds
