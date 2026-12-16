module

public import Silmaril.Dwarf.Line.Defs
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Line.Matrix
import Silmaril.Proofs.Dwarf.Line.Decoder

public section

namespace Silmaril.Proofs.Dwarf.Line
open Silmaril.Dwarf Silmaril.Dwarf.Line

theorem splitString_sound {e : Wire.Endian} {sections : Info.Sections} {fmt : Wire.Format}
    {i : Nat} {name : Path} (ok : splitString e sections fmt i = .ok name) :
    SplitString e sections fmt i name := by
  unfold splitString at ok
  cases hd : sections .strOffsets with
  | none => simp [hd, throw] at ok
  | some data =>
    simp only [hd, ok_bind, mapError_iff] at ok
    obtain ⟨⟨⟨f, body⟩, rest⟩, hc, ok⟩ := ok
    by_cases endTable : rest.remaining = 0
    · by_cases same : f = fmt
      · subst f
        simp [endTable, ok_bind, mapError_iff] at ok
        obtain ⟨ver, pad, hv, padding, entries, hp, ok⟩ := ok
        by_cases valid : ver = 5 ∧ padding = 0 ∧ entries.remaining % fmt.offsetSize = 0
        · obtain ⟨rfl, rfl, aligned⟩ := valid
          simp [aligned, ok_bind, mapError_iff] at ok
          obtain ⟨off, entry, str⟩ := ok
          obtain ⟨mid, len, partition⟩ := (Wire.contribution_iff _ _ _ _ _).mp hc
          exact ⟨data, mid, body, rest, pad, entries, off, hd, len, partition, endTable,
            (Wire.uint_iff ..).mp hv, (Wire.uint_iff ..).mp hp, aligned,
            Info.stringOffset_sound entry, Info.stringAt_sound str⟩
        · have bad : ¬ ver = 5 ∨ ¬ padding = 0 ∨ ¬ entries.remaining % fmt.offsetSize = 0 := by grind
          simp [bad, throw, bind, Except.bind] at ok
      · simp [endTable, same, throw, bind, Except.bind] at ok
    · simp [endTable, throw, bind, Except.bind] at ok

theorem anchor_iff (base part full : Path) :
    anchor base part = full ↔ Anchored base part full := by
  constructor
  · rintro rfl
    unfold anchor
    split
    · exact .absolute (by assumption)
    split
    · exact .current (by assumption)
    rename_i abs current
    have hn : part ≠ [] := fun h => current (.inl h)
    have hd : part ≠ [46] := fun h => current (.inr h)
    split
    · simpa using Anchored.relative (base := base) abs hn hd (.inl ⟨by assumption, rfl⟩)
    · exact .relative abs hn hd (.inr ⟨by assumption, rfl⟩)
  · intro h
    cases h with
    | absolute ha => simp [anchor, ha]
    | current hc => rcases hc with rfl | rfl <;> simp [anchor]
    | relative ha hn hd hs =>
      rcases hs with ⟨slash, rfl⟩ | ⟨slash, rfl⟩ <;> simp [anchor, ha, hn, hd, slash]

theorem resolvePosix_iff (key : FileKey) (imageDir full : Path) :
    key.resolvePosix imageDir = some full ↔ key.Names imageDir full := by
  simp [FileKey.resolvePosix, FileKey.Names, ← anchor_iff]

end Silmaril.Proofs.Dwarf.Line
