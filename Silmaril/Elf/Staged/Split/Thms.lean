module

public import Silmaril.Elf.Staged.Split.Defs
import Silmaril.Proofs.Elf.Staged.Split

/-! # Splitting a parse into stage views: what each view keeps

A parse `A : File` is the product of three views, each established by its own stage
(`Silmaril.Elf.Staged`): the layout `A.layout` (headers and section names, no payloads), the
section bodies `A.bodies`, and the loader view `A.loader` (`PT_DYNAMIC`, `PT_INTERP`, the
`DT_STRTAB` names). PROVED (standard axioms; longer proofs in
`Silmaril.Proofs.Elf.Staged.Split`):

* **No loss in the split.** `assemble_split`: `Layout.assemble` puts the three views back
  together into `A`; `split_inj`: two parses are equal exactly when their three views are.
  `layout_assemble`, `bodies_assemble`, `loader_assemble`: assembling and projecting give back
  each view (the bodies must be one per section).
* **What the layout forgets.** `layout_mapBodies`, `layout_withLoader`: the layout does not
  depend on the bodies or on the loader view, so a layout fact (`LayoutIs`) says nothing about
  either; a body or loader fact must be established separately (`Staged.parses_iff`).
* **One address translation, three names.** `offsetOf_layout`: `Layout.offsetOf` on the layout of
  a parse is `File.vToOff` (the loader's `DynElf.Elf.vToOff` is the same function on
  `Bridge.dynInfoOf`: `Bridge.vToOff_dynInfoOf`).
* **`vaddrOf` inverts `offsetOf` only on disjoint loads.** `vaddrOf_offsetOf`: when the `PT_LOAD`s
  occupy disjoint file bytes (`Layout.LoadsDisjoint`), the file offset of a mapped address maps
  back to it. `vaddrOf_offsetOf_overlap`: without it the round trip fails, on a layout mapping
  one file page at two addresses (as `ld -z noseparate-code` does).
-/

@[expose] public section

namespace Silmaril.Elf.Staged

open Silmaril.Formats.ELF (Header ProgramHeader)

/-! ## No loss in the split -/

/-- **A parse is its layout, bodies and loader view.** -/
theorem assemble_split (A : File) : A.layout.assemble A.bodies A.loader = A :=
  Proofs.Elf.Staged.Split.assemble_split A

/-- Two parses are equal exactly when their three views are. -/
theorem split_inj {A B : File} :
    A = B ↔ A.layout = B.layout ∧ A.bodies = B.bodies ∧ A.loader = B.loader :=
  Proofs.Elf.Staged.Split.split_inj

theorem layout_assemble {L : Layout} {bodies : List Body} (ld : Loader)
    (h : bodies.length = L.sections.length) : (L.assemble bodies ld).layout = L :=
  Proofs.Elf.Staged.Split.layout_assemble ld h

theorem bodies_assemble {L : Layout} {bodies : List Body} (ld : Loader)
    (h : bodies.length = L.sections.length) : (L.assemble bodies ld).bodies = bodies :=
  Proofs.Elf.Staged.Split.bodies_assemble ld h

theorem loader_assemble (L : Layout) (bodies : List Body) (ld : Loader) :
    (L.assemble bodies ld).loader = ld := rfl

/-! ## What the layout forgets -/

/-- **The layout forgets the bodies**: replacing every section body leaves it unchanged. -/
theorem layout_mapBodies (A : File) (f : Section → Body) :
    ({ A with sections := A.sections.map fun s => { s with body := f s } } : File).layout =
      A.layout := by
  simp [File.layout, Function.comp_def]

/-- **The layout forgets the loader view.** -/
theorem layout_withLoader (A : File) (ld : Loader) :
    (A.layout.assemble A.bodies ld).layout = A.layout := by
  rw [layout_assemble ld (by simp [File.bodies, File.layout])]

/-! ## Address translation -/

/-- **`Layout.offsetOf` is `File.vToOff`** on the layout of a parse. -/
theorem offsetOf_layout (A : File) (v : Nat) : A.layout.offsetOf v = A.vToOff v :=
  Proofs.Elf.Staged.Split.offsetOf_layout A v

/-- **On file-disjoint loads, `vaddrOf` inverts `offsetOf`.** -/
theorem vaddrOf_offsetOf {L : Layout} (hd : L.LoadsDisjoint) {v o : Nat}
    (h : L.offsetOf v = some o) : L.vaddrOf o = some v :=
  Proofs.Elf.Staged.Split.vaddrOf_offsetOf hd h

/-- A layout with two `PT_LOAD`s sharing file bytes: file page `[0, 0x1000)` at address 0, and its
upper half `[0x800, 0x1000)` again at `0x10800`. -/
def overlapLayout : Layout where
  header := ⟨0, 0, ET_DYN, 62, 1, 0, 64, 0, 0, 64, 56, 2, 64, 0, 0⟩
  phdrs := [⟨PT_LOAD, 5, 0, 0, 0, 0x1000, 0x1000, 0x1000⟩,
    ⟨PT_LOAD, 6, 0x800, 0x10800, 0x10800, 0x800, 0x800, 0x1000⟩]
  sections := []

/-- **Without disjointness, the round trip fails**: address `0x10900` is at file offset `0x900`,
which `vaddrOf` maps to `0x900` through the first load. -/
theorem vaddrOf_offsetOf_overlap :
    overlapLayout.offsetOf 0x10900 = some 0x900 ∧ overlapLayout.vaddrOf 0x900 = some 0x900 ∧
      ¬ overlapLayout.LoadsDisjoint := by
  refine ⟨by decide, by decide, fun hd => ?_⟩
  have := hd _ (.head _) _ (.tail _ (.head _)) rfl rfl (by decide)
  simp at this

end Silmaril.Elf.Staged
