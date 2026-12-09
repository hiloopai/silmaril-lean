module

public import Silmaril.Elf.Sqlelf.Sections.Defs
public import Silmaril.Elf.CAbi.Bridge.Thms
public import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Elf.Sqlelf.Sections

open Silmaril.Elf (Parses File Section parse)
open Silmaril.Elf.Sqlelf (SectionRow SectionsTable)
open Silmaril.Elf.Sqlelf.Sections
open Silmaril.Elf.CAbi.Bridge.Section (toSectionHeader ofSectionHeader)
open Silmaril.Formats.ELF (readHeader readSectionHeaders)
open Silmaril.X86.Link (Blob)

theorem mapM_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {out : List β}, l.mapM f = some out → List.Forall₂ (fun b a => f a = some b) out l
  | [], out, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact .nil
  | a :: l, out, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    exact .cons hb (mapM_forall₂ hbs)

theorem ofBlob_invalid_iff (path : String) (F : Blob) :
    ofBlob path F = .invalid ↔ parse F = none := by
  unfold ofBlob ofFile
  cases parse F with
  | none => simp
  | some A =>
    simp only [reduceCtorEq, iff_false]
    split
    · split <;> simp
    · simp

theorem row?_eq_some {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {s : Section}
    {r : SectionRow} (h : row? path bytes s = some r) :
    r.path = path ∧ asciiName? s.name = some r.name ∧ r.offset = s.header.offset ∧
      r.size = s.header.size ∧ typeName? s.header.kind = some r.type ∧
      r.content = content bytes s.header := by
  unfold row? at h
  obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  exact ⟨rfl, hn, rfl, rfl, ht, rfl⟩

theorem ofFile_rows {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {t : SectionsTable String} (h : ofFile path bytes A = .rows t) :
    Silmaril.Elf.Parse.ShdrsProfile A.header ∧
      List.Forall₂ (fun r s => row? path bytes s = some r) t.rows A.sections := by
  unfold ofFile at h
  split at h
  · rename_i hp
    split at h
    · rename_i rs hrs
      cases h
      exact ⟨hp, mapM_forall₂ hrs⟩
    · cases h
  · cases h

theorem ofBlob_rows {path : String} {F : Blob} {t : SectionsTable String}
    (h : ofBlob path F = .rows t) : ∃ A, Parses F A ∧ ofFile path F.bytes A = .rows t := by
  unfold ofBlob at h
  cases hA : parse F with
  | none => rw [hA] at h; cases h
  | some A => rw [hA] at h; exact ⟨A, hA, h⟩

theorem sections_eq_nil_of_count {F : Blob} {A : File} (hA : Parses F A)
    (hp : Silmaril.Elf.Parse.ShdrsProfile A.header) (hk : A.header.sectionCount = 0) :
    A.sections = [] := by
  have h := hA.readSectionHeaders hp
  have hz := hp.2.2
  simp only [hk, ↓reduceIte] at hz
  simp [readSectionHeaders, hk, hz, Option.pure_def] at h
  exact h

theorem ofBlob_rows_cabi {path : String} {F : Blob} {t : SectionsTable String}
    (h : ofBlob path F = .rows t) (hne : t.rows ≠ []) :
    ∃ hd cs, readHeader F.bytes = some hd ∧
      Silmaril.Elf.CAbi.Section.readStrictTable F.bytes F.bytes.size hd.sectionOffset
        hd.sectionEntrySize hd.sectionCount = some cs ∧
      List.Forall₂ (fun r c => r.path = path ∧ r.offset = c.sh_offset ∧ r.size = c.sh_size ∧
        typeName? c.sh_type = some r.type ∧ r.content = content F.bytes (toSectionHeader c))
        t.rows cs := by
  obtain ⟨A, hA, hf⟩ := ofBlob_rows h
  obtain ⟨hp, hall⟩ := ofFile_rows hf
  have hk : A.header.sectionCount ≠ 0 := by
    intro hk
    have := sections_eq_nil_of_count hA hp hk
    rw [this] at hall
    exact hne (List.forall₂_nil_right_iff.mp hall)
  refine ⟨A.header, _, hA.readHeader,
    Silmaril.Elf.CAbi.Bridge.Section.parses_shdrs hA hp hk, ?_⟩
  rw [List.forall₂_map_right_iff]
  refine hall.imp fun r s hr => ?_
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := row?_eq_some hr
  exact ⟨h1, h3, h4, h5, h6⟩

end Silmaril.Proofs.Elf.Sqlelf.Sections
