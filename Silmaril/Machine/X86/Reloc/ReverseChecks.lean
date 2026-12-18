module

import Silmaril.X86.Linking.Thms
import Silmaril.Machine.X86.Reloc.Defs

/-! With the canonical header first, a successful relative patch encodes
the same displacement after moving the place and symbol together. -/

open Silmaril.Formats.ELF Silmaril.Formats.ELF.Link
open Silmaril.X86.Linking.Relocation

private def moved (r : ResolvedRelocation) (delta : Nat) : ResolvedRelocation :=
  { r with symbolValue := r.symbolValue + delta, place := r.place + delta }

example (r : ResolvedRelocation) (delta : Nat) (pc : r.kind = 2 ∨ r.kind = 4)
    {bytes : Bytes} {p : Patch} (success : patch (moved r delta) bytes = .ok p) :
    p.bytes = encoded r.kind (value r) := by
  rw [(patch_spec success).2.2.2.1]
  simp only [moved, value, pc, ↓reduceIte, Nat.cast_add]
  congr 1; omega

example (p : Patch) (i : Nat) : Silmaril.Machine.Link.Covers p i ↔ Covers p i := Iff.rfl
