module

public import Silmaril.Formats.ELF.Category.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.ELF.Category
open Silmaril.Formats.ELF

private theorem mapM_mem {A B : Type} {f : A → Option B} {xs : List A} {ys : List B}
    {y : B} (h : xs.mapM f = some ys) (hy : y ∈ ys) : ∃ x, x ∈ xs ∧ f x = some y := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; simp at hy
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨a, ha, h⟩ := ih hzs hy
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

private theorem readObject_parts {bytes : Bytes} {file : ObjectFile}
    (h : readObject bytes = some file) :
    readHeader bytes = some file.header ∧
      ∃ headers strings, readObjectSections bytes headers strings = some file.sections := by
  simp only [readObject, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨header, hh, _, _, _, _, headers, _, _, _, null, _, _, _, names, _, _, _,
    strings, _, sections, hs, rest⟩ := h
  split at rest
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at rest
    obtain ⟨_, _, _, _, rfl⟩ := rest
    exact ⟨hh, headers, strings, hs⟩
  · cases rest

theorem readObject_header {bytes : Bytes} {file : ObjectFile} (h : readObject bytes = some file) :
    readHeader bytes = some file.header := (readObject_parts h).1

theorem objectRegions_bounded {bytes : Silmaril.Formats.Bytes} {file : ObjectFile}
    (parsed : readObject (toReaderBytes bytes) = some file) : ∀ region ∈ objectRegions file,
      region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length := by
  obtain ⟨headers, strings, hs⟩ := (readObject_parts parsed).2
  intro region hr
  obtain ⟨entry, hentry, found⟩ := List.mem_filterMap.mp hr
  dsimp only at found
  split at found
  · cases found
  · rename_i kind
    cases found
    obtain ⟨header, _, h⟩ := mapM_mem hs hentry
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, _, _, data, hd, rfl⟩ := h
    have backed : header.kind ≠ 8 := fun h => kind (Or.inr h)
    by_cases bound : header.offset + header.size ≤ (toReaderBytes bytes).size
    · exact ⟨Nat.le_add_right _ _, by simpa [toReaderBytes, Silmaril.Formats.Bytes.length] using bound⟩
    · simp [sectionData, backed, guard, bound] at hd

theorem checkedCst_spec {candidate : Silmaril.Formats.Bytes → Option Cst.File}
    {bytes : Silmaril.Formats.Bytes} {file : Cst.File} (h : checkedCst candidate bytes = some file) :
    file.Lossless (toReaderBytes bytes) ∧ readObject (toReaderBytes bytes) = some file.erase := by
  simp only [checkedCst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨file, _, _, checked, rfl⟩ := h
  unfold guard at checked
  split at checked
  · assumption
  · cases checked

theorem ofReaderBytes_toReaderBytes (bytes : Silmaril.Formats.Bytes) :
    ofReaderBytes (toReaderBytes bytes) = bytes := by
  rcases bytes with ⟨⟨data⟩⟩
  simp [ofReaderBytes, toReaderBytes, Array.map_map, Function.comp_def]

end Silmaril.Proofs.Formats.ELF.Category
