module

public import Silmaril.Elf.Bridge.Defs

/-! # Bridges: the loader's address translation

Proof for `Silmaril.Elf.Bridge.Thms` (standard axioms only): the loader's `DynElf.Elf.vToOff` on
the converted program headers is `File.vToOff`.
-/

@[expose] public section

namespace Silmaril.Proofs.Elf.Bridge.Projections

open Silmaril.Elf Silmaril.Elf.Bridge

theorem vToOff_dynInfoOf (A : File) (v : Nat) :
    Silmaril.Elf.Link.DynElf.Elf.vToOff (dynInfoOf A).phs v = A.vToOff v := by
  simp only [Silmaril.Elf.Link.DynElf.Elf.vToOff, dynInfoOf, File.vToOff, File.loads,
    List.find?_map, List.find?_filter, Option.map_map]
  congr 1
  congr 1
  funext ph
  cases h : ph.kind == 1 <;> simp_all [phdrToDyn, PT_LOAD]

end Silmaril.Proofs.Elf.Bridge.Projections
