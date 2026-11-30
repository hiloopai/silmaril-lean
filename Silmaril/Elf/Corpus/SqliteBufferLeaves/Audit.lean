module

import Silmaril.Elf.Corpus.SqliteBufferLeaves.Thms
import Silmaril.X86.BufferLeaf.IR.Thms
import Lean

open Silmaril.Elf.Corpus.SqliteBufferLeaves

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``og_get4, ``og_put4, ``og_placement_zero,
    ``o0_get4_layout, ``Silmaril.Elf.BufferLeaf.Verified.execute,
    ``Silmaril.X86.BufferLeaf.IR.recipe_sound, ``Silmaril.X86.BufferLeaf.IR.shiftOrGet_sound]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
