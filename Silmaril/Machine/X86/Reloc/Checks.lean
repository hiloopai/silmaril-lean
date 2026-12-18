module

import Silmaril.Machine.X86.Reloc.Defs
import Silmaril.X86.Linking.Thms

/-! Parse and link with the machine compatibility header loaded first.

The synthetic objects below lack symbol table sections and test AST linking only.
For a concrete byte-level link, see `Silmaril.X86.Linking.Fixture.linked`
via `Silmaril.Machine.X86.Reloc.Thms`.
-/

open Silmaril.Formats.ELF Silmaril.Formats.ELF.Link
open Silmaril.X86.Linking

private theorem parsed_link {raw : List Bytes} {objects : List ObjectFile}
    {layout : Layout} {absolute : AbsoluteSymbols} {sections : List LinkedSection}
    (parsed : raw.mapM readObject = some objects)
    (linked : Relocation.link objects layout absolute = some sections) :
    Relocation.linkBytes raw layout absolute = some sections :=
  (Relocation.linkBytes_of_parse parsed layout absolute).trans linked

example : Relocation.link [Checks.caller, Checks.callee] Checks.layout = some
    [⟨⟨0, 1⟩, 0x1000, 6, 4, #[0x20, 0, 0, 0]⟩, ⟨⟨1, 1⟩, 0x1020, 6, 1, #[0x90]⟩] :=
  Checks.succeeds
