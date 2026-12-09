module

public import Silmaril.Elf.Staged.Defs

/-! # Splitting a parse into stage views: definitions

`File.layout` and `File.loader` (`Silmaril.Elf.Staged`) project a parse onto the layout and the
loader view; `File.bodies` is the third projection, so the three split a parse with no loss
(`Staged.assemble_split`). `Layout.LoadsDisjoint` is the condition under which
`Layout.vaddrOf` inverts `Layout.offsetOf` (`Staged.vaddrOf_offsetOf`).

Caveats of the stage views, proved in `Silmaril.Elf.Staged.Split.Thms`:

* `Layout.offsetOf` is the same function as `File.vToOff` and the loader's
  `DynElf.Elf.vToOff` (`Staged.offsetOf_layout`, `Bridge.vToOff_dynInfoOf`).
* `Layout.vaddrOf` goes through the first `PT_LOAD` whose file bytes contain the offset; when two
  loads share file bytes (a page mapped twice, as `ld -z noseparate-code` lays out) it need not
  invert `offsetOf` (`Staged.vaddrOf_offsetOf_overlap`).
* `Layout.boundsOk` sizes the header tables with the fixed ELF64 entry sizes (56, 64), which
  `Parse.phdrs` and `Parse.shdrs` require of a parsed layout's header.
-/

@[expose] public section

namespace Silmaril.Elf.Staged

/-- The section bodies of a parse, one per section, in order: what `File.layout` forgets. -/
def _root_.Silmaril.Elf.File.bodies (A : File) : List Body := A.sections.map (·.body)

/-- The `PT_LOAD` segments of a layout occupy pairwise disjoint file bytes (distinct entries). -/
def Layout.LoadsDisjoint (L : Layout) : Prop :=
  ∀ p ∈ L.phdrs, ∀ q ∈ L.phdrs, p.kind = PT_LOAD → q.kind = PT_LOAD → p ≠ q →
    p.offset + p.fileSize ≤ q.offset ∨ q.offset + q.fileSize ≤ p.offset

end Silmaril.Elf.Staged
