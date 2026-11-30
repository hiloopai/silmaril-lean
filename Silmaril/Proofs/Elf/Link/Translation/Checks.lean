module

public import Silmaril.Elf.Link.Translation.Defs
public import Silmaril.Semantics.ModuleTranslation.Link.Thms
public import Silmaril.X86.Linking.Defs

@[expose] public section

namespace Silmaril.Proofs.Elf.Link.Translation

open Silmaril.Elf.Link.Translation
open Silmaril.Formats.ELF (ObjectFile)
open Silmaril.Formats.ELF.Link (LinkedSection link)
open Silmaril.Semantics.ModuleTranslation.Link
open Silmaril.X86.Linking.Checks (caller callee defined layout nullSymbol)
open Silmaril.X86.Linking.Relocation (accepts relocate)

def placement : StaticPlacement := ⟨layout, []⟩

/-- The caller's PC-relative relocation is patched with the displacement to
the callee placed 32 bytes away. -/
theorem relocated_caller :
    ((caller, callee), [⟨⟨0, 1⟩, 0x1000, 6, 4, #[0x20, 0, 0, 0]⟩,
      ⟨⟨1, 1⟩, 0x1020, 6, 1, #[0x90]⟩]) ∈ staticSections accepts relocate placement := rfl

def calleeG : ObjectFile :=
  { callee with symbols := [nullSymbol, { defined with name := [103] }] }

def collapse (obj : ObjectFile) : ObjectFile :=
  { obj with symbols := obj.symbols.map (fun s => if s.name = [103] then { s with name := [102] } else s) }

/-- Changing the strong name from g to f preserves the independently placed
object's linked section bytes and address. -/
theorem standalone_right_translation :
    link accepts relocate [calleeG] [⟨⟨0, 1⟩, 0x1000⟩] [] =
      some [⟨⟨0, 1⟩, 0x1000, 6, 1, #[0x90]⟩] ∧
    link accepts relocate [collapse calleeG] [⟨⟨0, 1⟩, 0x1000⟩] [] =
      some [⟨⟨0, 1⟩, 0x1000, 6, 1, #[0x90]⟩] := ⟨rfl, rfl⟩

def twoCallees : List LinkedSection :=
  [⟨⟨0, 1⟩, 0x1000, 6, 1, #[0x90]⟩, ⟨⟨1, 1⟩, 0x1020, 6, 1, #[0x90]⟩]

theorem distinct_names_link :
    ((callee, calleeG), twoCallees) ∈ staticSections accepts relocate placement := rfl

/-- The left translation is identity and the right translation passes the
standalone check. The translated pair defines f twice. -/
theorem duplicate_name_rejected (out : List LinkedSection) :
    ((callee, collapse calleeG), out) ∉ staticSections accepts relocate placement := by
  change link accepts relocate [callee, collapse calleeG] layout [] ≠ some out
  have rejected : link accepts relocate [callee, collapse calleeG] layout [] = none := rfl
  rw [rejected]
  intro impossible
  cases impossible

theorem name_collapse_breaks_forth :
    ¬ Forth (staticSections accepts relocate placement) (staticSections accepts relocate placement)
      SetRel.id collapse.graph SetRel.id := by
  intro forth
  obtain ⟨out, linked, _⟩ :=
    forth (b := (callee, collapse calleeG)) distinct_names_link ⟨rfl, rfl⟩
  exact duplicate_name_rejected out linked

theorem name_collapse_breaks_decomposition :
    ¬ Decomposes (staticSections accepts relocate placement) (staticSections accepts relocate placement)
      SetRel.id collapse.graph SetRel.id := by
  intro h
  obtain ⟨⟨left, right⟩, hl, hr, linked⟩ := decomposes_iff.mp h distinct_names_link
    (show (twoCallees, twoCallees) ∈ SetRel.id from rfl)
  have sameLeft : callee = left := hl
  have sameRight : collapse calleeG = right := hr
  subst left
  subst right
  exact duplicate_name_rejected twoCallees linked

end Silmaril.Proofs.Elf.Link.Translation
